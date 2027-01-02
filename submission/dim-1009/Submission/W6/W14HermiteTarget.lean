import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1009` Hermite Multiplier (`gamma = 78287689 / 10000 = 7828.768900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x17 -> 171x6` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `300833599` (`gamma_exact = 7828.607272 <= 7828.768900`).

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
def W14_GAMMA_NUM : Nat := 78287689
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 17 W14_EPS_172
  , .primal 171 6 W14_EPS_172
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
[0, 2546095104, 5087138432, 7623129984, 10154069760, 12679957760, 15200793984, 17716578432, 20227311104, 22732992000,
  25233621120, 27729198464, 30219724032, 32705197824, 35185619840, 37660990080, 40131308544, 42596575232, 45056790144, 47511953280,
  49962064640, 52407124224, 54847132032, 57282088064, 59711992320, 62136844800, 64556645504, 66971394432, 69381091584, 71785736960,
  74185330560, 76579872384, 78969362432, 81353800704, 83733187200, 86107521920, 88476804864, 90841036032, 93200215424, 95554343040,
  97903418880, 100247442944, 102586415232, 104920335744, 107249204480, 109573021440, 111891786624, 114205500032, 116514161664, 118817771520,
  121116329600, 123409835904, 125698290432, 127981693184, 130260044160, 132533343360, 134801590784, 137064786432, 139322930304, 141576022400,
  143824062720, 146067051264, 148304988032, 150537873024, 152765706240, 154988487680, 157206217344, 159418895232, 161626521344, 163829095680,
  166026618240, 168219089024, 170406508032, 172588875264, 174766190720, 176938454400, 179105666304, 181267826432, 183424934784, 185576991360,
  187723996160, 189865949184, 192002850432, 194134699904, 196261497600, 198383243520, 200499937664, 202611580032, 204718170624, 206819709440,
  208916196480, 211007631744, 213094015232, 215175346944, 217251626880, 219322855040, 221389031424, 223450156032, 225506228864, 227557249920,
  229603219200, 231644136704, 233680002432, 235710816384, 237736578560, 239757288960, 241772947584, 243783554432, 245789109504, 247789612800,
  249785064320, 251775464064, 253760812032, 255741108224, 257716352640, 259686545280, 261651686144, 263611775232, 265566812544, 267516798080,
  269461731840, 271401613824, 273336444032, 275266222464, 277190949120, 279110624000, 281025247104, 282934818432, 284839337984, 286738805760,
  288633221760, 290522585984, 292406898432, 294286159104, 296160368000, 298029525120, 299893630464, 301752684032, 303606685824, 305455635840,
  307299534080, 309138380544, 310972175232, 312800918144, 314624609280, 316443248640, 318256836224, 320065372032, 321868856064, 323667288320,
  325460668800, 327248997504, 329032274432, 330810499584, 332583672960, 334351794560, 336114864384, 337872882432, 339625848704, 341373763200,
  343116625920, 344854436864, 346587196032, 348314903424, 350037559040, 351755162880, 353467714944, 355175215232, 356877663744, 358575060480,
  360267405440, 361954698624, 363636940032, 365314129664, 366986267520, 368653353600, 370315387904, 371972370432, 373624301184, 375271180160,
  376913007360, 378549782784, 380181506432, 381808178304, 383429798400, 385046366720, 386657883264, 388264348032, 389865761024, 391462122240,
  393053431680, 394639689344, 396220895232, 397797049344, 399368151680, 400934202240, 402495201024, 404051148032, 405602043264, 407147886720,
  408688678400, 410224418304, 411755106432, 413280742784, 414801327360, 416316860160, 417827341184, 419332770432, 420833147904, 422328473600,
  423818747520, 425303969664, 426784140032, 428259258624, 429729325440, 431194340480, 432654303744, 434109215232, 435559074944, 437003882880,
  438443639040, 439878343424, 441307996032, 442732596864, 444152145920, 445566643200, 446976088704, 448380482432, 449779824384, 451174114560,
  452563352960, 453947539584, 455326674432, 456700757504, 458069788800, 459433768320, 460792696064, 462146572032, 463495396224, 464839168640,
  466177889280, 467511558144, 468840175232, 470163740544, 471482254080, 472795715840, 474104125824, 475407484032, 476705790464, 477999045120,
  479287248000, 480570399104, 481848498432, 483121545984, 484389541760, 485652485760, 486910377984, 488163218432, 489411007104, 490653744000,
  491891429120, 493124062464, 494351644032, 495574173824, 496791651840, 498004078080, 499211452544, 500413775232, 501611046144, 502803265280,
  503990432640, 505172548224, 506349612032, 507521624064, 508688584320, 509850492800, 511007349504, 512159154432, 513305907584, 514447608960,
  515584258560, 516715856384, 517842402432, 518963896704, 520080339200, 521191729920, 522298068864, 523399356032, 524495591424, 525586775040,
  526672906880, 527753986944, 528830015232, 529900991744, 530966916480, 532027789440, 533083610624, 534134380032, 535180097664, 536220763520,
  537256377600, 538286939904, 539312450432, 540332909184, 541348316160, 542358671360, 543363974784, 544364226432, 545359426304, 546349574400,
  547334670720, 548314715264, 549289708032, 550259649024, 551224538240, 552184375680, 553139161344, 554088895232, 555033577344, 555973207680,
  556907786240, 557837313024, 558761788032, 559681211264, 560595582720, 561504902400, 562409170304, 563308386432, 564202550784, 565091663360,
  565975724160, 566854733184, 567728690432, 568597595904, 569461449600, 570320251520, 571174001664, 572022700032, 572866346624, 573704941440,
  574538484480, 575366975744, 576190415232, 577008802944, 577822138880, 578630423040, 579433655424, 580231836032, 581024964864, 581813041920,
  582596067200, 583374040704, 584146962432, 584914832384, 585677650560, 586435416960, 587188131584, 587935794432, 588678405504, 589415964800,
  590148472320, 590875928064, 591598332032, 592315684224, 593027984640, 593735233280, 594437430144, 595134575232, 595826668544, 596513710080,
  597195699840, 597872637824, 598544524032, 599211358464, 599873141120, 600529872000, 601181551104, 601828178432, 602469753984, 603106277760,
  603737749760, 604364169984, 604985538432, 605601855104, 606213120000, 606819333120, 607420494464, 608016604032, 608607661824, 609193667840,
  609774622080, 610350524544, 610921375232, 611487174144, 612047921280, 612603616640, 613154260224, 613699852032, 614240392064, 614775880320,
  615306316800, 615831701504, 616352034432, 616867315584, 617377544960, 617882722560, 618382848384, 618877922432, 619367944704, 619852915200,
  620332833920, 620807700864, 621277516032, 621742279424, 622201991040, 622656650880, 623106258944, 623550815232, 623990319744, 624424772480,
  624854173440, 625278522624, 625697820032, 626112065664, 626521259520, 626925401600, 627324491904, 627718530432, 628107517184, 628491452160,
  628870335360, 629244166784, 629612946432, 629976674304, 630335350400, 630688974720, 631037547264, 631381068032, 631719537024, 632052954240,
  632381319680, 632704633344, 633022895232, 633336105344, 633644263680, 633947370240, 634245425024, 634538428032, 634826379264, 635109278720,
  635387126400, 635659922304, 635927666432, 636190358784, 636447999360, 636700588160, 636948125184, 637190610432, 637428043904, 637660425600,
  637887755520, 638110033664, 638327260032, 638539434624, 638746557440, 638948628480, 639145647744, 639337615232, 639524530944, 639706394880,
  639883207040, 640054967424, 640221676032, 640383332864, 640539937920, 640691491200, 640837992704, 640979442432, 641115840384, 641247186560,
  641373480960, 641494723584, 641610914432, 641722053504, 641828140800, 641929176320, 642025160064, 642116092032, 642201972224, 642282800640,
  642358577280, 642429302144, 642494975232, 642555596544, 642611166080, 642661683840, 642707149824, 642747564032, 642782926464, 642813237120,
  642838496000, 642858703104, 642873858432, 642883961984, 642889013760, 642889013760, 642883961984, 642873858432, 642858703104, 642838496000,
  642813237120, 642782926464, 642747564032, 642707149824, 642661683840, 642611166080, 642555596544, 642494975232, 642429302144, 642358577280,
  642282800640, 642201972224, 642116092032, 642025160064, 641929176320, 641828140800, 641722053504, 641610914432, 641494723584, 641373480960,
  641247186560, 641115840384, 640979442432, 640837992704, 640691491200, 640539937920, 640383332864, 640221676032, 640054967424, 639883207040,
  639706394880, 639524530944, 639337615232, 639145647744, 638948628480, 638746557440, 638539434624, 638327260032, 638110033664, 637887755520,
  637660425600, 637428043904, 637190610432, 636948125184, 636700588160, 636447999360, 636190358784, 635927666432, 635659922304, 635387126400,
  635109278720, 634826379264, 634538428032, 634245425024, 633947370240, 633644263680, 633336105344, 633022895232, 632704633344, 632381319680,
  632052954240, 631719537024, 631381068032, 631037547264, 630688974720, 630335350400, 629976674304, 629612946432, 629244166784, 628870335360,
  628491452160, 628107517184, 627718530432, 627324491904, 626925401600, 626521259520, 626112065664, 625697820032, 625278522624, 624854173440,
  624424772480, 623990319744, 623550815232, 623106258944, 622656650880, 622201991040, 621742279424, 621277516032, 620807700864, 620332833920,
  619852915200, 619367944704, 618877922432, 618382848384, 617882722560, 617377544960, 616867315584, 616352034432, 615831701504, 615306316800,
  614775880320, 614240392064, 613699852032, 613154260224, 612603616640, 612047921280, 611487174144, 610921375232, 610350524544, 609774622080,
  609193667840, 608607661824, 608016604032, 607420494464, 606819333120, 606213120000, 605601855104, 604985538432, 604364169984, 603737749760,
  603106277760, 602469753984, 601828178432, 601181551104, 600529872000, 599873141120, 599211358464, 598544524032, 597872637824, 597195699840,
  596513710080, 595826668544, 595134575232, 594437430144, 593735233280, 593027984640, 592315684224, 591598332032, 590875928064, 590148472320,
  589415964800, 588678405504, 587935794432, 587188131584, 586435416960, 585677650560, 584914832384, 584146962432, 583374040704, 582596067200,
  581813041920, 581024964864, 580231836032, 579433655424, 578630423040, 577822138880, 577008802944, 576190415232, 575366975744, 574538484480,
  573704941440, 572866346624, 572022700032, 571174001664, 570320251520, 569461449600, 568597595904, 567728690432, 566854733184, 565975724160,
  565091663360, 564202550784, 563308386432, 562409170304, 561504902400, 560595582720, 559681211264, 558761788032, 557837313024, 556907786240,
  555973207680, 555033577344, 554088895232, 553139161344, 552184375680, 551224538240, 550259649024, 549289708032, 548314715264, 547334670720,
  546349574400, 545359426304, 544364226432, 543363974784, 542358671360, 541348316160, 540332909184, 539312450432, 538286939904, 537256377600,
  536220763520, 535180097664, 534134380032, 533083610624, 532027789440, 530966916480, 529900991744, 528830015232, 527753986944, 526672906880,
  525586775040, 524495591424, 523399356032, 522298068864, 521191729920, 520080339200, 518963896704, 517842402432, 516715856384, 515584258560,
  514447608960, 513305907584, 512159154432, 511007349504, 509850492800, 508688584320, 507521624064, 506349612032, 505172548224, 503990432640,
  502803265280, 501611046144, 500413775232, 499211452544, 498004078080, 496791651840, 495574173824, 494351644032, 493124062464, 491891429120,
  490653744000, 489411007104, 488163218432, 486910377984, 485652485760, 484389541760, 483121545984, 481848498432, 480570399104, 479287248000,
  477999045120, 476705790464, 475407484032, 474104125824, 472795715840, 471482254080, 470163740544, 468840175232, 467511558144, 466177889280,
  464839168640, 463495396224, 462146572032, 460792696064, 459433768320, 458069788800, 456700757504, 455326674432, 453947539584, 452563352960,
  451174114560, 449779824384, 448380482432, 446976088704, 445566643200, 444152145920, 442732596864, 441307996032, 439878343424, 438443639040,
  437003882880, 435559074944, 434109215232, 432654303744, 431194340480, 429729325440, 428259258624, 426784140032, 425303969664, 423818747520,
  422328473600, 420833147904, 419332770432, 417827341184, 416316860160, 414801327360, 413280742784, 411755106432, 410224418304, 408688678400,
  407147886720, 405602043264, 404051148032, 402495201024, 400934202240, 399368151680, 397797049344, 396220895232, 394639689344, 393053431680,
  391462122240, 389865761024, 388264348032, 386657883264, 385046366720, 383429798400, 381808178304, 380181506432, 378549782784, 376913007360,
  375271180160, 373624301184, 371972370432, 370315387904, 368653353600, 366986267520, 365314129664, 363636940032, 361954698624, 360267405440,
  358575060480, 356877663744, 355175215232, 353467714944, 351755162880, 350037559040, 348314903424, 346587196032, 344854436864, 343116625920,
  341373763200, 339625848704, 337872882432, 336114864384, 334351794560, 332583672960, 330810499584, 329032274432, 327248997504, 325460668800,
  323667288320, 321868856064, 320065372032, 318256836224, 316443248640, 314624609280, 312800918144, 310972175232, 309138380544, 307299534080,
  305455635840, 303606685824, 301752684032, 299893630464, 298029525120, 296160368000, 294286159104, 292406898432, 290522585984, 288633221760,
  286738805760, 284839337984, 282934818432, 281025247104, 279110624000, 277190949120, 275266222464, 273336444032, 271401613824, 269461731840,
  267516798080, 265566812544, 263611775232, 261651686144, 259686545280, 257716352640, 255741108224, 253760812032, 251775464064, 249785064320,
  247789612800, 245789109504, 243783554432, 241772947584, 239757288960, 237736578560, 235710816384, 233680002432, 231644136704, 229603219200,
  227557249920, 225506228864, 223450156032, 221389031424, 219322855040, 217251626880, 215175346944, 213094015232, 211007631744, 208916196480,
  206819709440, 204718170624, 202611580032, 200499937664, 198383243520, 196261497600, 194134699904, 192002850432, 189865949184, 187723996160,
  185576991360, 183424934784, 181267826432, 179105666304, 176938454400, 174766190720, 172588875264, 170406508032, 168219089024, 166026618240,
  163829095680, 161626521344, 159418895232, 157206217344, 154988487680, 152765706240, 150537873024, 148304988032, 146067051264, 143824062720,
  141576022400, 139322930304, 137064786432, 134801590784, 132533343360, 130260044160, 127981693184, 125698290432, 123409835904, 121116329600,
  118817771520, 116514161664, 114205500032, 111891786624, 109573021440, 107249204480, 104920335744, 102586415232, 100247442944, 97903418880,
  95554343040, 93200215424, 90841036032, 88476804864, 86107521920, 83733187200, 81353800704, 78969362432, 76579872384, 74185330560,
  71785736960, 69381091584, 66971394432, 64556645504, 62136844800, 59711992320, 57282088064, 54847132032, 52407124224, 49962064640,
  47511953280, 45056790144, 42596575232, 40131308544, 37660990080, 35185619840, 32705197824, 30219724032, 27729198464, 25233621120,
  22732992000, 20227311104, 17716578432, 15200793984, 12679957760, 10154069760, 7623129984, 5087138432, 2546095104, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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

private def sStar130 : List Nat :=
[0, 363196029, 725672553, 1087429572, 1448467086, 1808785094, 2168383597, 2527262595, 2885422088, 3242862076,
  3599582559, 3955583537, 4310865010, 4665426978, 5019269441, 5372392399, 5724795851, 6076479798, 6427444240, 6777689177,
  7127214609, 7476020536, 7824106958, 8171473875, 8518121287, 8864049194, 9209257596, 9553746493, 9897515885, 10240565773,
  10582896156, 10924507034, 11265398407, 11605570275, 11945022638, 12283755496, 12621768849, 12959062697, 13295637040, 13631491878,
  13966627211, 14301043039, 14634739362, 14967716181, 15299973495, 15631511304, 15962329608, 16292428407, 16621807701, 16950467490,
  17278407774, 17605628553, 17932129827, 18257911596, 18582973860, 18907316620, 19230939875, 19553843625, 19876027870, 20197492610,
  20518237845, 20838263575, 21157569800, 21476156520, 21794023735, 22111171445, 22427599649, 22743308348, 23058297542, 23372567231,
  23686117415, 23998948094, 24311059268, 24622450937, 24933123100, 25243075758, 25552308911, 25860822559, 26168616701, 26475691338,
  26782046470, 27087682097, 27392598218, 27696794834, 28000271944, 28303029549, 28605067649, 28906386243, 29206985332, 29506864915,
  29806024993, 30104465566, 30402186633, 30699188195, 30995470251, 31291032802, 31585875847, 31879999387, 32173403421, 32466087950,
  32758052973, 33049298491, 33339824503, 33629631010, 33918718011, 34207085507, 34494733497, 34781661982, 35067870961, 35353360435,
  35638130403, 35922180866, 36205511824, 36488123276, 36770015223, 37051187665, 37331640601, 37611374032, 37890387958, 38168682379,
  38446257295, 38723112706, 38999248612, 39274665013, 39549361909, 39823339300, 40096597186, 40369135567, 40640954443, 40912053815,
  41182433682, 41452094044, 41721034902, 41989256255, 42256758103, 42523540447, 42789603287, 43054946622, 43319570453, 43583474779,
  43846659601, 44109124919, 44370870733, 44631897042, 44892203847, 45151791148, 45410658945, 45668807238, 45926236027, 46182945312,
  46438935092, 46694205368, 46948756140, 47202587408, 47455699172, 47708091432, 47959764188, 48210717440, 48460951188, 48710465432,
  48959260171, 49207335406, 49454691137, 49701327364, 49947244086, 50192441304, 50436919018, 50680677227, 50923715932, 51166035132,
  51407634827, 51648515018, 51888675704, 52128116885, 52366838561, 52604840732, 52842123398, 53078686559, 53314530214, 53549654364,
  53784059008, 54017744147, 54250709780, 54482955907, 54714482529, 54945289645, 55175377255, 55404745358, 55633393955, 55861323046,
  56088532630, 56315022708, 56540793279, 56765844344, 56990175902, 57213787953, 57436680497, 57658853534, 57880307064, 58101041086,
  58321055601, 58540350609, 58758926110, 58976782103, 59193918589, 59410335567, 59626033038, 59841011001, 60055269457, 60268808405,
  60481627846, 60693727779, 60905108205, 61115769123, 61325710534, 61534932437, 61743434833, 61951217722, 62158281104, 62364624979,
  62570249347, 62775154208, 62979339563, 63182805411, 63385551753, 63587578589, 63788885919, 63989473743, 64189342061, 64388490874,
  64586920182, 64784629985, 64981620283, 65177891076, 65373442365, 65568274150, 65762386431, 65955779209, 66148452483, 66340406254,
  66531640523, 66722155289, 66911950553, 67101026315, 67289382576, 67477019335, 67663936593, 67850134350, 68035612606, 68220371362,
  68404410618, 68587730373, 68770330629, 68952211385, 69133372641, 69313814398, 69493536655, 69672539413, 69850822672, 70028386432,
  70205230693, 70381355455, 70556760718, 70731446481, 70905412745, 71078659510, 71251186776, 71422994542, 71594082809, 71764451576,
  71934100843, 72103030610, 72271240876, 72438731641, 72605502905, 72771554668, 72936886929, 73101499688, 73265392945, 73428566699,
  73591020950, 73752755697, 73913770940, 74074066679, 74233642913, 74392499641, 74550636863, 74708054579, 74864752788, 75020731489,
  75175990682, 75330530366, 75484350541, 75637451206, 75789832361, 75941494005, 76092436137, 76242658757, 76392161864, 76540945458,
  76689009539, 76836354106, 76982979158, 77128884695, 77274070716, 77418537221, 77562284210, 77705311682, 77847619637, 77989208075,
  78130076995, 78270226397, 78409656281, 78548366646, 78686357493, 78823628821, 78960180630, 79096012920, 79231125691, 79365518944,
  79499192678, 79632146894, 79764381591, 79895896770, 80026692432, 80156768576, 80286125203, 80414762314, 80542679909, 80669877989,
  80796356554, 80922115605, 81047155143, 81171475168, 81295075682, 81417956685, 81540118178, 81661560163, 81782282640, 81902285611,
  82021569077, 82140133039, 82257977498, 82375102455, 82491507912, 82607193871, 82722160333, 82836407299, 82949934771, 83062742750,
  83174831238, 83286200236, 83396849746, 83506779769, 83615990307, 83724481362, 83832252935, 83939305027, 84045637640, 84151250776,
  84256144435, 84360318619, 84463773330, 84566508568, 84668524334, 84769820629, 84870397454, 84970254810, 85069392697, 85167811116,
  85265510067, 85362489549, 85458749563, 85554290109, 85649111186, 85743212793, 85836594929, 85929257594, 86021200787, 86112424506,
  86202928750, 86292713517, 86381778806, 86470124614, 86557750940, 86644657781, 86730845135, 86816313000, 86901061373, 86985090252,
  87068399633, 87150989514, 87232859892, 87314010764, 87394442127, 87474153977, 87553146312, 87631419128, 87708972422, 87785806191,
  87861920431, 87937315139, 88011990312, 88085945947, 88159182040, 88231698588, 88303495588, 88374573037, 88444930932, 88514569270,
  88583488049, 88651687265, 88719166917, 88785927001, 88851967516, 88917288459, 88981889828, 89045771622, 89108933839, 89171376477,
  89233099536, 89294103014, 89354386910, 89413951224, 89472795956, 89530921106, 89588326673, 89645012658, 89700979062, 89756225886,
  89810753130, 89864560797, 89917648888, 89970017405, 90021666350, 90072595726, 90122805535, 90172295781, 90221066467, 90269117597,
  90316449174, 90363061203, 90408953689, 90454126636, 90498580049, 90542313934, 90585328296, 90627623141, 90669198475, 90710054304,
  90750190635, 90789607474, 90828304828, 90866282705, 90903541111, 90940080054, 90975899542, 91010999583, 91045380184, 91079041353,
  91111983098, 91144205427, 91175708349, 91206491871, 91236556002, 91265900749, 91294526121, 91322432125, 91349618769, 91376086061,
  91401834008, 91426862617, 91451171895, 91474761848, 91497632483, 91519783806, 91541215822, 91561928536, 91581921952, 91601196074,
  91619750906, 91637586449, 91654702706, 91671099677, 91686777362, 91701735760, 91715974869, 91729494686, 91742295206, 91754376424,
  91765738332, 91776380922, 91786304184, 91795508105, 91803992672, 91811757870, 91818803682, 91825130091, 91830737079, 91835624625,
  91839792710, 91843241312, 91845970410, 91847979983, 91849270008, 91849840463, 91849691325, 91848822572, 91847234181, 91844926130,
  91841898398, 91838150962, 91833683802, 91828496897, 91822590227, 91815963773, 91808617516, 91800551438, 91791765523, 91782259754,
  91772034116, 91761088596, 91749423180, 91737037856, 91723932614, 91710107444, 91695562338, 91680297289, 91664312291, 91647607340,
  91630182433, 91612037568, 91593172745, 91573587965, 91553283230, 91532258545, 91510513915, 91488049347, 91464864850, 91440960434,
  91416336110, 91390991892, 91364927795, 91338143835, 91310640029, 91282416396, 91253472957, 91223809734, 91193426750, 91162324030,
  91130501599, 91097959485, 91064697716, 91030716321, 90996015331, 90960594777, 90924454692, 90887595109, 90850016064, 90811717591,
  90772699726, 90732962506, 90692505969, 90651330153, 90609435096, 90566820838, 90523487418, 90479434875, 90434663250, 90389172582,
  90342962911, 90296034277, 90248386719, 90200020277, 90150934990, 90101130896, 90050608033, 89999366439, 89947406149, 89894727198,
  89841329621, 89787213451, 89732378719, 89676825455, 89620553688, 89563563443, 89505854746, 89447427619, 89388282082, 89328418153,
  89267835847, 89206535176, 89144516149, 89081778772, 89018323048, 88954148976, 88889256550, 88823645762, 88757316599, 88690269043,
  88622503071, 88554018655, 88484815762, 88414894354, 88344254386, 88272895806, 88200818557, 88128022574, 88054507785, 87980274110,
  87905321460, 87829649739, 87753258840, 87676148647, 87598319034, 87519769864, 87440500988, 87360512245, 87279803460, 87198374444,
  87116224993, 87033354887, 86949763887, 86865451774, 86780418345, 86694663416, 86608186818, 86520988399, 86433068022, 86344425571,
  86255060941, 86164974041, 86074164795, 85982633141, 85890379030, 85797402427, 85703703310, 85609281669, 85514137506, 85418270834,
  85321681679, 85224370076, 85126336073, 85027579726, 84928101101, 84827900275, 84726977332, 84625332366, 84522965479, 84419876781,
  84316066389, 84211534428, 84106281030, 84000306334, 83893610484, 83786193630, 83678055928, 83569197540, 83459618631, 83349319371,
  83238299934, 83126560498, 83014101245, 82900922364, 82787024058, 82672406530, 82557069984, 82441014626, 82324240662, 82206748298,
  82088537741, 81969609195, 81849962870, 81729598974, 81608517713, 81486719290, 81364203907, 81240971760, 81117023045, 80992357953,
  80866976671, 80740879382, 80614066264, 80486537491, 80358293231, 80229333646, 80099658893, 79969269121, 79838164476, 79706345097,
  79573811115, 79440562653, 79306599824, 79171922732, 79036531473, 78900426132, 78763606783, 78626073488, 78487826299, 78348865257,
  78209190389, 78068801709, 77927699217, 77785882902, 77643352739, 77500108684, 77356150680, 77211478653, 77066092510, 76919992144,
  76773177426, 76625648212, 76477404335, 76328445609, 76178771828, 76028382762, 75877278159, 75725457744, 75572921217, 75419668252,
  75265698497, 75111011573, 74955607071, 74799484553, 74642643552, 74485083567, 74326804065, 74167804476, 74008084194, 73847642574,
  73686478931, 73524592539, 73361982627, 73198648377, 73034588924, 72869803351, 72704290688, 72538049905, 72371079914, 72203379561,
  72034947623, 71865782804, 71695883730, 71525248942, 71353876888, 71181765917, 71008914269, 70835320061, 70660981277, 70485895747,
  70310061128, 70133474864, 69956139078, 69778055938, 69599227492, 69419655627, 69239342275, 69058289332, 68876499377, 68693973629,
  68510713913, 68326722019, 68141999700, 67956548669, 67770370605, 67583467147, 67395839898, 67207490378, 67018420114, 66828630597,
  66638123280, 66446899577, 66254960865, 66062308434, 65868943586, 65674867583, 65480081650, 65284586972, 65088384646, 64891475780,
  64693861443, 64495542665, 64296520436, 64096795707, 63896369388, 63695242350, 63493415370, 63290889237, 63087664699, 62883742464,
  62679123198, 62473807525, 62267796702, 62061092502, 61853695289, 61645605499, 61436823409, 61227349251, 61017183330, 60806325787,
  60594776717, 60382536900, 60169606332, 59955984961, 59741672687, 59526669362, 59310974788, 59094588717, 58877510983, 58659741235,
  58441279069, 58222124030, 58002275745, 57781733648, 57560497118, 57338565619, 57115938414, 56892615149, 56668595112, 56443877380,
  56218460968, 55992344826, 55765527840, 55538008989, 55309787024, 55080860624, 54851228399, 54620888886, 54389840719, 54158082282,
  53925611879, 53692427734, 53458528253, 53223911628, 52988575563, 52752518092, 52515737060, 52278230043, 52039994834, 51801028782,
  51561329527, 51320894156, 51079719940, 50837803952, 50595143125, 50351734295, 50107574134, 49862659145, 49616985712, 49370550064,
  49123348273, 48875376256, 48626629715, 48377104352, 48126795478, 47875698195, 47623807385, 47371117693, 47117623512, 46863318973,
  46608197916, 46352253879, 46095480071, 45837869434, 45579414412, 45320107030, 45059938861, 44798900976, 44536983894, 44274177527,
  44010471107, 43745853136, 43480311196, 43213831880, 42946400638, 42678001574, 42408617201, 42138228078, 41866812361, 41594345139,
  41320796715, 41046772643, 40772280845, 40497307942, 40221834950, 39945869810, 39669409641, 39392545139, 39115102003, 38837160520,
  38558717677, 38279770422, 38000315659, 37720350251, 37439871015, 37158874726, 36877352208, 36595306049, 36312732880, 36029629285,
  35745991796, 35461816894, 35177094816, 34891828135, 34606013170, 34319646195, 34032723401, 33745234467, 33457181952, 33168561892,
  32879370232, 32589602863, 32299255609, 32008324228, 31716804403, 31424684821, 31131967954, 30838649264, 30544724132, 30250187858,
  29955035661, 29659350447, 29363200594, 29066404764, 28768972569, 28470883730, 28172132746, 27872729405, 27572652619, 27271896595,
  26970550449, 26668512989, 26365778034, 26062339308, 25758190373, 25453324674, 25147735534, 24841433250, 24534393659, 24226609640,
  23918073877, 23608796925, 23298753103, 22987934622, 22676352190, 22363978869, 22050863852, 21736960280, 21422239897, 21106693698,
  20790312405, 20473086522, 20155027159, 19836103405, 19516304978, 19195621338, 18874041604, 18551577088, 18228193776, 17903879811,
  17578623005, 17252445100, 16925316946, 16597173160, 16268054290, 15937933864, 15606774767, 15274602858, 14941357977, 14607075548,
  14271681176, 13935196061, 13597591413, 13258846408, 12918945136, 12577863324, 12235575495, 11892062751, 11547301458, 11201267117,
  10853936003, 10505275805, 10155282487, 9803900718, 9451098669, 9096842782, 8741097323, 8383824097, 8024983324, 7664531449,
  7302423047, 6938608779, 6573047199, 6205666443, 5836404713, 5465194980, 5091963722, 4716630250, 4339106139, 3959292827,
  3577084754, 3192350825, 2804950075, 2414720402, 2021472220, 1624983008, 1224981106, 821134736, 413023431, 0]

private def eVec130 : List Nat :=
[0, 3814618, 7625976, 11434039, 15238772, 19040142, 22838112, 26632649, 30423718, 34211285,
  37995316, 41775775, 45552629, 49325843, 53095384, 56861217, 60623309, 64381625, 68136132, 71886796,
  75633583, 79376459, 83115391, 86850345, 90581289, 94308188, 98031009, 101749719, 105464284, 109174673,
  112880851, 116582785, 120280444, 123973793, 127662800, 131347433, 135027659, 138703445, 142374759, 146041568,
  149703840, 153361542, 157014644, 160663112, 164306914, 167946019, 171580394, 175210008, 178834829, 182454825,
  186069965, 189680217, 193285550, 196885932, 200481332, 204071718, 207657061, 211237327, 214812488, 218382511,
  221947366, 225507021, 229061447, 232610613, 236154488, 239693041, 243226243, 246754063, 250276470, 253793435,
  257304928, 260810918, 264311376, 267806272, 271295575, 274779257, 278257288, 281729639, 285196279, 288657179,
  292112311, 295561645, 299005152, 302442803, 305874569, 309300421, 312720330, 316134268, 319542206, 322944116,
  326339969, 329729737, 333113391, 336490904, 339862247, 343227391, 346586311, 349938976, 353285361, 356625436,
  359959175, 363286549, 366607532, 369922096, 373230214, 376531859, 379827004, 383115621, 386397683, 389673165,
  392942039, 396204279, 399459857, 402708748, 405950925, 409186363, 412415034, 415636912, 418851972, 422060188,
  425261533, 428455983, 431643511, 434824092, 437997700, 441164310, 444323897, 447476435, 450621899, 453760265,
  456891507, 460015601, 463132521, 466242244, 469344744, 472439997, 475527979, 478608665, 481682031, 484748054,
  487806708, 490857971, 493901817, 496938225, 499967169, 502988626, 506002574, 509008988, 512007845, 514999122,
  517982797, 520958845, 523927245, 526887972, 529841006, 532786322, 535723899, 538653714, 541575745, 544489969,
  547396365, 550294910, 553185583, 556068361, 558943223, 561810147, 564669112, 567520096, 570363078, 573198036,
  576024950, 578843798, 581654559, 584457213, 587251739, 590038116, 592816323, 595586340, 598348147, 601101723,
  603847048, 606584102, 609312865, 612033318, 614745439, 617449210, 620144612, 622831623, 625510226, 628180401,
  630842129, 633495390, 636140165, 638776437, 641404185, 644023391, 646634037, 649236103, 651829573, 654414427,
  656990647, 659558214, 662117112, 664667323, 667208827, 669741608, 672265648, 674780930, 677287436, 679785149,
  682274051, 684754126, 687225357, 689687726, 692141218, 694585814, 697021500, 699448257, 701866070, 704274923,
  706674799, 709065683, 711447558, 713820408, 716184218, 718538972, 720884654, 723221250, 725548743, 727867118,
  730176361, 732476456, 734767388, 737049143, 739321706, 741585061, 743839195, 746084093, 748319741, 750546125,
  752763230, 754971042, 757169548, 759358734, 761538585, 763709089, 765870232, 768022001, 770164381, 772297361,
  774420927, 776535066, 778639764, 780735011, 782820791, 784897094, 786963907, 789021217, 791069012, 793107280,
  795136008, 797155186, 799164800, 801164840, 803155294, 805136150, 807107397, 809069023, 811021017, 812963369,
  814896067, 816819100, 818732457, 820636128, 822530103, 824414370, 826288919, 828153741, 830008824, 831854159,
  833689737, 835515546, 837331577, 839137821, 840934268, 842720909, 844497735, 846264735, 848021901, 849769224,
  851506696, 853234306, 854952048, 856659911, 858357887, 860045969, 861724148, 863392415, 865050762, 866699183,
  868337668, 869966210, 871584801, 873193434, 874792101, 876380796, 877959510, 879528237, 881086969, 882635700,
  884174423, 885703131, 887221817, 888730476, 890229100, 891717683, 893196220, 894664703, 896123128, 897571488,
  899009777, 900437991, 901856122, 903264166, 904662118, 906049971, 907427722, 908795364, 910152894, 911500306,
  912837595, 914164757, 915481787, 916788681, 918085435, 919372044, 920648505, 921914812, 923170963, 924416954,
  925652780, 926878439, 928093926, 929299239, 930494374, 931679328, 932854098, 934018681, 935173073, 936317273,
  937451278, 938575085, 939688691, 940792095, 941885293, 942968285, 944041067, 945103638, 946155996, 947198139,
  948230066, 949251775, 950263264, 951264533, 952255580, 953236404, 954207004, 955167379, 956117528, 957057450,
  957987145, 958906612, 959815851, 960714862, 961603644, 962482197, 963350521, 964208617, 965056484, 965894122,
  966721532, 967538715, 968345671, 969142401, 969928905, 970705185, 971471241, 972227074, 972972686, 973708078,
  974433251, 975148206, 975852946, 976547472, 977231786, 977905889, 978569784, 979223472, 979866957, 980500239,
  981123321, 981736207, 982338898, 982931397, 983513707, 984085830, 984647771, 985199531, 985741113, 986272522,
  986793761, 987304832, 987805740, 988296488, 988777080, 989247519, 989707810, 990157957, 990597963, 991027834,
  991447573, 991857185, 992256674, 992646045, 993025302, 993394451, 993753497, 994102443, 994441297, 994770062,
  995088744, 995397348, 995695880, 995984346, 996262750, 996531100, 996789400, 997037657, 997275877, 997504066,
  997722230, 997930375, 998128509, 998316637, 998494766, 998662903, 998821054, 998969227, 999107429, 999235666,
  999353947, 999462277, 999560664, 999649117, 999727642, 999796247, 999854940, 999903729, 999942621, 999971625,
  999990749, 1000000000, 999999388, 999988920, 999968605, 999938451, 999898468, 999848663, 999789046, 999719626,
  999640411, 999551411, 999452634, 999344091, 999225789, 999097740, 998959952, 998812434, 998655197, 998488250,
  998311603, 998125267, 997929250, 997723563, 997508216, 997283220, 997048585, 996804321, 996550438, 996286948,
  996013861, 995731188, 995438939, 995137125, 994825758, 994504848, 994174407, 993834446, 993484976, 993126008,
  992757554, 992379626, 991992235, 991595392, 991189111, 990773401, 990348277, 989913749, 989469830, 989016531,
  988553866, 988081847, 987600486, 987109796, 986609789, 986100478, 985581876, 985053996, 984516851, 983970454,
  983414818, 982849957, 982275883, 981692611, 981100153, 980498524, 979887737, 979267805, 978638743, 978000565,
  977353285, 976696916, 976031473, 975356971, 974673423, 973980844, 973279249, 972568652, 971849067, 971120511,
  970382997, 969636540, 968881156, 968116859, 967343665, 966561589, 965770647, 964970853, 964162223, 963344773,
  962518519, 961683475, 960839659, 959987085, 959125770, 958255730, 957376981, 956489538, 955593419, 954688639,
  953775216, 952853164, 951922502, 950983245, 950035410, 949079014, 948114073, 947140605, 946158627, 945168155,
  944169206, 943161798, 942145947, 941121672, 940088989, 939047915, 937998469, 936940667, 935874527, 934800067,
  933717305, 932626257, 931526943, 930419379, 929303584, 928179576, 927047372, 925906990, 924758450, 923601768,
  922436964, 921264055, 920083059, 918893996, 917696883, 916491739, 915278583, 914057432, 912828307, 911591224,
  910346203, 909093263, 907832423, 906563701, 905287116, 904002686, 902710432, 901410372, 900102525, 898786909,
  897463545, 896132451, 894793647, 893447151, 892092983, 890731162, 889361708, 887984639, 886599975, 885207736,
  883807941, 882400609, 880985761, 879563414, 878133591, 876696309, 875251589, 873799453, 872339918, 870873007,
  869398740, 867917138, 866428220, 864932009, 863428525, 861917790, 860399824, 858874649, 857342286, 855802758,
  854256085, 852702289, 851141392, 849573416, 847998384, 846416316, 844827236, 843231164, 841628125, 840018140,
  838401231, 836777421, 835146732, 833509188, 831864811, 830213623, 828555647, 826890907, 825219425, 823541224,
  821856326, 820164756, 818466536, 816761690, 815050239, 813332208, 811607620, 809876498, 808138865, 806394745,
  804644161, 802887137, 801123694, 799353859, 797577652, 795795099, 794006222, 792211045, 790409591, 788601884,
  786787948, 784967806, 783141481, 781308997, 779470378, 777625647, 775774827, 773917943, 772055017, 770186073,
  768311135, 766430227, 764543371, 762650591, 760751911, 758847355, 756936945, 755020705, 753098659, 751170830,
  749237242, 747297917, 745352880, 743402153, 741445761, 739483725, 737516070, 735542819, 733563995, 731579621,
  729589720, 727594316, 725593432, 723587090, 721575315, 719558128, 717535554, 715507614, 713474332, 711435730,
  709391833, 707342661, 705288239, 703228589, 701163733, 699093695, 697018496, 694938160, 692852710, 690762166,
  688666553, 686565892, 684460206, 682349518, 680233848, 678113220, 675987656, 673857178, 671721808, 669581568,
  667436480, 665286567, 663131849, 660972348, 658808088, 656639088, 654465372, 652286960, 650103874, 647916136,
  645723767, 643526788, 641325235, 639119144, 636908549, 634693484, 632473985, 630250084, 628021817, 625789216,
  623552316, 621311148, 619065747, 616816144, 614562371, 612304462, 610042447, 607776358, 605506227, 603232085,
  600953962, 598671890, 596385898, 594096017, 591802276, 589504705, 587203335, 584898193, 582589310, 580276713,
  577960431, 575640493, 573316927, 570989761, 568659022, 566324738, 563986937, 561645644, 559300888, 556952694,
  554601090, 552246101, 549887753, 547526072, 545161085, 542792816, 540421290, 538046534, 535668570, 533287425,
  530903122, 528515687, 526125142, 523731513, 521334822, 518935093, 516532350, 514126616, 511717913, 509306265,
  506891694, 504474224, 502053875, 499630670, 497204632, 494775781, 492344141, 489909731, 487472574, 485032690,
  482590100, 480144826, 477696888, 475246306, 472793101, 470337293, 467878902, 465417948, 462954451, 460488429,
  458019903, 455548892, 453075415, 450599491, 448121138, 445640376, 443157223, 440671697, 438183816, 435693600,
  433201065, 430706229, 428209111, 425709727, 423208096, 420704234, 418198159, 415689887, 413179436, 410666822,
  408152062, 405635173, 403116170, 400595070, 398071890, 395546645, 393019351, 390490024, 387958679, 385425333,
  382890000, 380352695, 377813435, 375272233, 372729105, 370184066, 367637130, 365088312, 362537627, 359985089,
  357430711, 354874509, 352316496, 349756686, 347195093, 344631731, 342066613, 339499753, 336931164, 334360860,
  331788854, 329216848, 326644842, 324072836, 321500830, 318928824, 316356818, 313784812, 311212806, 308640800,
  306068794, 303496788, 300924782, 298352776, 295780770, 293208764, 290636758, 288064752, 285492746, 282920740,
  280348734, 277776728, 275204722, 272632716, 270060710, 267488704, 264916698, 262344692, 259772686, 257200680,
  254628674, 252056668, 249484662, 246912656, 244340650, 241768644, 239196638, 236624632, 234052626, 231480620,
  228908614, 226336608, 223764602, 221192596, 218620590, 216048584, 213476578, 210904572, 208332566, 205760560,
  203188553, 200616546, 198044539, 195472532, 192900525, 190328518, 187756511, 185184504, 182612497, 180040490,
  177468483, 174896476, 172324469, 169752462, 167180455, 164608448, 162036441, 159464434, 156892427, 154320420,
  151748413, 149176406, 146604399, 144032392, 141460385, 138888378, 136316371, 133744364, 131172357, 128600350,
  126028343, 123456336, 120884329, 118312322, 115740315, 113168308, 110596301, 108024294, 105452287, 102880280,
  100308273, 97736266, 95164259, 92592252, 90020245, 87448238, 84876231, 82304224, 79732217, 77160210,
  74588203, 72016196, 69444189, 66872182, 64300175, 61728168, 59156161, 56584154, 54012147, 51440140,
  48868133, 46296126, 43724119, 41152112, 38580105, 36008098, 33436091, 30864084, 28292077, 25720070,
  23148063, 20576056, 18004049, 15432042, 12860035, 10288028, 7716021, 5144014, 2572007, 0]

private def u130 : List Nat :=
[0, 363196030, 725672554, 1087429573, 1448467087, 1808785095, 2168383598, 2527262596, 2885422089, 3242862077,
  3599582560, 3955583538, 4310865011, 4665426979, 5019269442, 5372392401, 5724795853, 6076479800, 6427444242, 6777689179,
  7127214611, 7476020538, 7824106960, 8171473877, 8518121289, 8864049196, 9209257598, 9553746495, 9897515887, 10240565775,
  10582896159, 10924507037, 11265398410, 11605570278, 11945022641, 12283755499, 12621768852, 12959062700, 13295637043, 13631491881,
  13966627214, 14301043042, 14634739365, 14967716184, 15299973498, 15631511308, 15962329612, 16292428411, 16621807705, 16950467494,
  17278407778, 17605628557, 17932129831, 18257911600, 18582973864, 18907316624, 19230939879, 19553843629, 19876027874, 20197492614,
  20518237849, 20838263580, 21157569805, 21476156525, 21794023740, 22111171450, 22427599654, 22743308353, 23058297547, 23372567236,
  23686117420, 23998948099, 24311059273, 24622450942, 24933123105, 25243075763, 25552308917, 25860822565, 26168616707, 26475691344,
  26782046476, 27087682103, 27392598224, 27696794840, 28000271950, 28303029555, 28605067655, 28906386249, 29206985338, 29506864921,
  29806024999, 30104465572, 30402186639, 30699188202, 30995470258, 31291032809, 31585875854, 31879999394, 32173403428, 32466087957,
  32758052980, 33049298498, 33339824510, 33629631017, 33918718018, 34207085514, 34494733504, 34781661989, 35067870968, 35353360443,
  35638130411, 35922180874, 36205511832, 36488123284, 36770015231, 37051187673, 37331640609, 37611374040, 37890387966, 38168682387,
  38446257303, 38723112714, 38999248620, 39274665021, 39549361917, 39823339308, 40096597194, 40369135576, 40640954452, 40912053824,
  41182433691, 41452094053, 41721034911, 41989256264, 42256758112, 42523540456, 42789603296, 43054946631, 43319570462, 43583474788,
  43846659610, 44109124928, 44370870742, 44631897051, 44892203856, 45151791158, 45410658955, 45668807248, 45926236037, 46182945322,
  46438935102, 46694205378, 46948756150, 47202587418, 47455699182, 47708091442, 47959764198, 48210717450, 48460951198, 48710465442,
  48959260181, 49207335416, 49454691147, 49701327375, 49947244097, 50192441315, 50436919029, 50680677238, 50923715943, 51166035143,
  51407634838, 51648515029, 51888675715, 52128116896, 52366838572, 52604840743, 52842123409, 53078686570, 53314530225, 53549654375,
  53784059019, 54017744158, 54250709791, 54482955919, 54714482541, 54945289657, 55175377267, 55404745370, 55633393967, 55861323058,
  56088532642, 56315022720, 56540793291, 56765844356, 56990175914, 57213787965, 57436680509, 57658853546, 57880307076, 58101041098,
  58321055613, 58540350621, 58758926122, 58976782115, 59193918602, 59410335580, 59626033051, 59841011014, 60055269470, 60268808418,
  60481627859, 60693727792, 60905108218, 61115769136, 61325710547, 61534932450, 61743434846, 61951217735, 62158281117, 62364624992,
  62570249360, 62775154221, 62979339576, 63182805424, 63385551766, 63587578602, 63788885932, 63989473757, 64189342075, 64388490888,
  64586920196, 64784629999, 64981620297, 65177891090, 65373442379, 65568274164, 65762386445, 65955779223, 66148452497, 66340406268,
  66531640537, 66722155303, 66911950567, 67101026329, 67289382590, 67477019349, 67663936607, 67850134364, 68035612620, 68220371376,
  68404410632, 68587730387, 68770330644, 68952211400, 69133372656, 69313814413, 69493536670, 69672539428, 69850822687, 70028386447,
  70205230708, 70381355470, 70556760733, 70731446496, 70905412760, 71078659525, 71251186791, 71422994557, 71594082824, 71764451591,
  71934100858, 72103030625, 72271240891, 72438731656, 72605502920, 72771554683, 72936886944, 73101499703, 73265392960, 73428566714,
  73591020966, 73752755713, 73913770956, 74074066695, 74233642929, 74392499657, 74550636879, 74708054595, 74864752804, 75020731505,
  75175990698, 75330530382, 75484350557, 75637451222, 75789832377, 75941494021, 76092436153, 76242658773, 76392161880, 76540945474,
  76689009555, 76836354122, 76982979174, 77128884711, 77274070732, 77418537237, 77562284226, 77705311698, 77847619653, 77989208091,
  78130077011, 78270226413, 78409656297, 78548366662, 78686357510, 78823628838, 78960180647, 79096012937, 79231125708, 79365518961,
  79499192695, 79632146911, 79764381608, 79895896787, 80026692449, 80156768593, 80286125220, 80414762331, 80542679926, 80669878006,
  80796356571, 80922115622, 81047155160, 81171475185, 81295075699, 81417956702, 81540118195, 81661560180, 81782282657, 81902285628,
  82021569094, 82140133056, 82257977515, 82375102472, 82491507929, 82607193888, 82722160350, 82836407316, 82949934788, 83062742767,
  83174831255, 83286200253, 83396849763, 83506779786, 83615990324, 83724481379, 83832252952, 83939305045, 84045637658, 84151250794,
  84256144453, 84360318637, 84463773348, 84566508586, 84668524352, 84769820647, 84870397472, 84970254828, 85069392715, 85167811134,
  85265510085, 85362489567, 85458749581, 85554290127, 85649111204, 85743212811, 85836594947, 85929257612, 86021200805, 86112424524,
  86202928768, 86292713535, 86381778824, 86470124632, 86557750958, 86644657799, 86730845153, 86816313018, 86901061391, 86985090270,
  87068399651, 87150989532, 87232859910, 87314010782, 87394442145, 87474153995, 87553146330, 87631419146, 87708972440, 87785806209,
  87861920449, 87937315157, 88011990330, 88085945965, 88159182058, 88231698606, 88303495606, 88374573055, 88444930950, 88514569288,
  88583488067, 88651687283, 88719166935, 88785927019, 88851967534, 88917288477, 88981889846, 89045771640, 89108933857, 89171376495,
  89233099554, 89294103032, 89354386928, 89413951242, 89472795974, 89530921124, 89588326691, 89645012676, 89700979080, 89756225904,
  89810753148, 89864560815, 89917648906, 89970017423, 90021666368, 90072595744, 90122805553, 90172295799, 90221066485, 90269117615,
  90316449192, 90363061221, 90408953707, 90454126654, 90498580067, 90542313952, 90585328314, 90627623159, 90669198493, 90710054322,
  90750190653, 90789607492, 90828304846, 90866282723, 90903541129, 90940080072, 90975899560, 91010999601, 91045380202, 91079041371,
  91111983116, 91144205445, 91175708367, 91206491889, 91236556020, 91265900767, 91294526139, 91322432143, 91349618787, 91376086079,
  91401834026, 91426862635, 91451171913, 91474761866, 91497632501, 91519783824, 91541215840, 91561928554, 91581921970, 91601196092,
  91619750924, 91637586467, 91654702724, 91671099695, 91686777380, 91701735778, 91715974887, 91729494704, 91742295224, 91754376442,
  91765738350, 91776380940, 91786304202, 91795508123, 91803992690, 91811757888, 91818803700, 91825130109, 91830737097, 91835624643,
  91839792728, 91843241330, 91845970428, 91847980001, 91849270026, 91849840481, 91849691343, 91848822590, 91847234199, 91844926148,
  91841898416, 91838150980, 91833683820, 91828496915, 91822590245, 91815963791, 91808617534, 91800551456, 91791765541, 91782259772,
  91772034134, 91761088614, 91749423198, 91737037874, 91723932632, 91710107462, 91695562356, 91680297307, 91664312309, 91647607358,
  91630182451, 91612037586, 91593172763, 91573587983, 91553283248, 91532258563, 91510513933, 91488049365, 91464864868, 91440960452,
  91416336128, 91390991910, 91364927813, 91338143853, 91310640047, 91282416414, 91253472975, 91223809752, 91193426768, 91162324048,
  91130501617, 91097959503, 91064697734, 91030716339, 90996015349, 90960594795, 90924454710, 90887595127, 90850016082, 90811717609,
  90772699744, 90732962524, 90692505987, 90651330171, 90609435114, 90566820856, 90523487436, 90479434893, 90434663268, 90389172600,
  90342962928, 90296034294, 90248386736, 90200020294, 90150935007, 90101130913, 90050608050, 89999366456, 89947406166, 89894727215,
  89841329638, 89787213468, 89732378736, 89676825472, 89620553705, 89563563460, 89505854763, 89447427636, 89388282099, 89328418170,
  89267835864, 89206535193, 89144516166, 89081778789, 89018323065, 88954148993, 88889256567, 88823645779, 88757316616, 88690269060,
  88622503088, 88554018672, 88484815779, 88414894371, 88344254403, 88272895823, 88200818574, 88128022591, 88054507802, 87980274127,
  87905321477, 87829649756, 87753258857, 87676148664, 87598319051, 87519769881, 87440501005, 87360512261, 87279803476, 87198374460,
  87116225009, 87033354903, 86949763903, 86865451790, 86780418361, 86694663432, 86608186834, 86520988415, 86433068038, 86344425587,
  86255060957, 86164974057, 86074164811, 85982633157, 85890379046, 85797402443, 85703703326, 85609281685, 85514137522, 85418270850,
  85321681695, 85224370092, 85126336089, 85027579742, 84928101117, 84827900291, 84726977348, 84625332382, 84522965495, 84419876797,
  84316066405, 84211534444, 84106281046, 84000306350, 83893610499, 83786193645, 83678055943, 83569197555, 83459618646, 83349319386,
  83238299949, 83126560513, 83014101260, 82900922379, 82787024073, 82672406545, 82557069999, 82441014641, 82324240677, 82206748313,
  82088537756, 81969609210, 81849962885, 81729598989, 81608517728, 81486719305, 81364203922, 81240971775, 81117023060, 80992357968,
  80866976686, 80740879397, 80614066279, 80486537506, 80358293246, 80229333660, 80099658907, 79969269135, 79838164490, 79706345111,
  79573811129, 79440562667, 79306599838, 79171922746, 79036531487, 78900426146, 78763606797, 78626073502, 78487826313, 78348865271,
  78209190403, 78068801723, 77927699231, 77785882916, 77643352753, 77500108698, 77356150694, 77211478667, 77066092524, 76919992158,
  76773177440, 76625648226, 76477404349, 76328445623, 76178771841, 76028382775, 75877278172, 75725457757, 75572921230, 75419668265,
  75265698510, 75111011586, 74955607084, 74799484566, 74642643565, 74485083580, 74326804078, 74167804489, 74008084207, 73847642587,
  73686478944, 73524592552, 73361982640, 73198648390, 73034588937, 72869803364, 72704290701, 72538049918, 72371079927, 72203379574,
  72034947636, 71865782816, 71695883742, 71525248954, 71353876900, 71181765929, 71008914281, 70835320073, 70660981289, 70485895759,
  70310061140, 70133474876, 69956139090, 69778055950, 69599227504, 69419655639, 69239342287, 69058289344, 68876499389, 68693973641,
  68510713925, 68326722031, 68141999712, 67956548681, 67770370617, 67583467159, 67395839909, 67207490389, 67018420125, 66828630608,
  66638123291, 66446899588, 66254960876, 66062308445, 65868943597, 65674867594, 65480081661, 65284586983, 65088384657, 64891475791,
  64693861454, 64495542676, 64296520447, 64096795718, 63896369399, 63695242361, 63493415381, 63290889248, 63087664710, 62883742475,
  62679123208, 62473807535, 62267796712, 62061092512, 61853695299, 61645605509, 61436823419, 61227349261, 61017183340, 60806325797,
  60594776727, 60382536910, 60169606342, 59955984971, 59741672697, 59526669372, 59310974798, 59094588727, 58877510993, 58659741245,
  58441279079, 58222124040, 58002275755, 57781733657, 57560497127, 57338565628, 57115938423, 56892615158, 56668595121, 56443877389,
  56218460977, 55992344835, 55765527849, 55538008998, 55309787033, 55080860633, 54851228408, 54620888895, 54389840728, 54158082291,
  53925611888, 53692427743, 53458528262, 53223911637, 52988575572, 52752518101, 52515737068, 52278230051, 52039994842, 51801028790,
  51561329535, 51320894164, 51079719948, 50837803960, 50595143133, 50351734303, 50107574142, 49862659153, 49616985720, 49370550072,
  49123348281, 48875376264, 48626629723, 48377104360, 48126795486, 47875698203, 47623807393, 47371117701, 47117623519, 46863318980,
  46608197923, 46352253886, 46095480078, 45837869441, 45579414419, 45320107037, 45059938868, 44798900983, 44536983901, 44274177534,
  44010471114, 43745853143, 43480311203, 43213831887, 42946400645, 42678001581, 42408617208, 42138228085, 41866812368, 41594345146,
  41320796721, 41046772649, 40772280851, 40497307948, 40221834956, 39945869816, 39669409647, 39392545145, 39115102009, 38837160526,
  38558717683, 38279770428, 38000315665, 37720350257, 37439871021, 37158874732, 36877352214, 36595306055, 36312732886, 36029629291,
  35745991802, 35461816899, 35177094821, 34891828140, 34606013175, 34319646200, 34032723406, 33745234472, 33457181957, 33168561897,
  32879370237, 32589602868, 32299255614, 32008324233, 31716804408, 31424684826, 31131967959, 30838649269, 30544724137, 30250187863,
  29955035666, 29659350452, 29363200599, 29066404768, 28768972573, 28470883734, 28172132750, 27872729409, 27572652623, 27271896599,
  26970550453, 26668512993, 26365778038, 26062339312, 25758190377, 25453324678, 25147735538, 24841433254, 24534393663, 24226609644,
  23918073881, 23608796929, 23298753107, 22987934626, 22676352194, 22363978872, 22050863855, 21736960283, 21422239900, 21106693701,
  20790312408, 20473086525, 20155027162, 19836103408, 19516304981, 19195621341, 18874041607, 18551577091, 18228193779, 17903879814,
  17578623008, 17252445103, 16925316949, 16597173163, 16268054293, 15937933867, 15606774769, 15274602860, 14941357979, 14607075550,
  14271681178, 13935196063, 13597591415, 13258846410, 12918945138, 12577863326, 12235575497, 11892062753, 11547301460, 11201267119,
  10853936005, 10505275807, 10155282489, 9803900720, 9451098671, 9096842784, 8741097325, 8383824099, 8024983325, 7664531450,
  7302423048, 6938608780, 6573047200, 6205666444, 5836404714, 5465194981, 5091963723, 4716630251, 4339106140, 3959292828,
  3577084755, 3192350826, 2804950076, 2414720403, 2021472221, 1624983009, 1224981107, 821134737, 413023432, 0]

private def c169_out : List Nat :=
[0, 341646800, 682657665, 1023032313, 1362770462, 1701871832, 2040336142, 2378163114, 2715352468, 3051903927,
  3387817213, 3723092050, 4057728162, 4391725274, 4725083111, 5057801400, 5389879867, 5721318240, 6052116248, 6382273619,
  6711790083, 7040665371, 7368899213, 7696491342, 8023441489, 8349749388, 8675414773, 9000437378, 9324816939, 9648553191,
  9971645871, 10294094717, 10615899466, 10937059857, 11257575629, 11577446523, 11896672279, 12215252638, 12533187342, 12850476135,
  13167118760, 13483114960, 13798464481, 14113167068, 14427222468, 14740630427, 15053390693, 15365503014, 15676967139, 15987782818,
  16297949801, 16607467838, 16916336682, 17224556085, 17532125799, 17839045579, 18145315178, 18450934352, 18755902857, 19060220448,
  19363886883, 19666901920, 19969265317, 20270976833, 20572036227, 20872443260, 21172197694, 21471299289, 21769747809, 22067543016,
  22364684674, 22661172548, 22957006402, 23252186002, 23546711115, 23840581508, 24133796948, 24426357204, 24718262045, 25009511241,
  25300104562, 25590041779, 25879322664, 26167946989, 26455914527, 26743225052, 27029878338, 27315874160, 27601212294, 27885892517,
  28169914605, 28453278335, 28735983486, 29018029837, 29299417168, 29580145259, 29860213890, 30139622844, 30418371902, 30696460847,
  30973889463, 31250657534, 31526764844, 31802211179, 32076996325, 32351120069, 32624582198, 32897382500, 33169520764, 33440996779,
  33711810335, 33981961222, 34251449231, 34520274155, 34788435786, 35055933917, 35322768341, 35588938853, 35854445248, 36119287322,
  36383464870, 36646977690, 36909825579, 37172008335, 37433525757, 37694377644, 37954563796, 38214084014, 38472938098, 38731125851,
  38988647075, 39245501573, 39501689148, 39757209605, 40012062749, 40266248384, 40519766317, 40772616355, 41024798305, 41276311974,
  41527157171, 41777333705, 42026841385, 42275680022, 42523849426, 42771349409, 43018179782, 43264340358, 43509830950, 43754651372,
  43998801438, 44242280963, 44485089762, 44727227651, 44968694447, 45209489967, 45449614028, 45689066449, 45927847048, 46165955645,
  46403392060, 46640156113, 46876247626, 47111666420, 47346412317, 47580485140, 47813884712, 48046610858, 48278663401, 48510042167,
  48740746981, 48970777670, 49200134060, 49428815979, 49656823254, 49884155713, 50110813186, 50336795502, 50562102491, 50786733984,
  51010689811, 51233969805, 51456573798, 51678501622, 51899753111, 52120328099, 52340226420, 52559447910, 52777992404, 52995859738,
  53213049749, 53429562274, 53645397150, 53860554216, 54075033311, 54288834275, 54501956947, 54714401168, 54926166779, 55137253622,
  55347661539, 55557390373, 55766439966, 55974810163, 56182500808, 56389511746, 56595842823, 56801493884, 57006464776, 57210755347,
  57414365444, 57617294915, 57819543608, 58021111373, 58221998060, 58422203519, 58621727602, 58820570159, 59018731042, 59216210104,
  59413007198, 59609122178, 59804554898, 59999305212, 60193372975, 60386758043, 60579460272, 60771479519, 60962815641, 61153468496,
  61343437942, 61532723838, 61721326043, 61909244416, 62096478818, 62283029110, 62468895153, 62654076808, 62838573938, 63022386405,
  63205514072, 63387956804, 63569714464, 63750786916, 63931174026, 64110875659, 64289891680, 64468221956, 64645866354, 64822824740,
  64999096983, 65174682950, 65349582509, 65523795529, 65697321879, 65870161429, 66042314048, 66213779607, 66384557976, 66554649026,
  66724052629, 66892768656, 67060796980, 67228137472, 67394790006, 67560754455, 67726030693, 67890618593, 68054518030, 68217728879,
  68380251015, 68542084313, 68703228649, 68863683900, 69023449942, 69182526652, 69340913907, 69498611586, 69655619566, 69811937727,
  69967565947, 70122504106, 70276752083, 70430309759, 70583177015, 70735353731, 70886839789, 71037635072, 71187739461, 71337152839,
  71485875090, 71633906097, 71781245745, 71927893918, 72073850501, 72219115380, 72363688441, 72507569570, 72650758654, 72793255581,
  72935060238, 73076172514, 73216592298, 73356319479, 73495353947, 73633695592, 73771344306, 73908299979, 74044562504, 74180131772,
  74315007677, 74449190112, 74582678971, 74715474149, 74847575540, 74978983040, 75109696544, 75239715950, 75369041154, 75497672054,
  75625608547, 75752850533, 75879397910, 76005250578, 76130408437, 76254871388, 76378639332, 76501712170, 76624089805, 76745772139,
  76866759075, 76987050517, 77106646370, 77225546537, 77343750924, 77461259436, 77578071980, 77694188461, 77809608787, 77924332865,
  78038360603, 78151691910, 78264326693, 78376264862, 78487506327, 78598050997, 78707898782, 78817049593, 78925503342, 79033259939,
  79140319296, 79246681325, 79352345938, 79457313047, 79561582565, 79665154405, 79768028481, 79870204705, 79971682992, 80072463255,
  80172545408, 80271929364, 80370615038, 80468602344, 80565891196, 80662481508, 80758373194, 80853566168, 80948060344, 81041855635,
  81134951955, 81227349217, 81319047334, 81410046219, 81500345784, 81589945941, 81678846601, 81767047675, 81854549074, 81941350707,
  82027452485, 82112854317, 82197556113, 82281557782, 82364859234, 82447460378, 82529361124, 82610561381, 82691061059, 82770860069,
  82849958320, 82928355723, 83006052189, 83083047630, 83159341957, 83234935082, 83309826918, 83384017378, 83457506376, 83530293826,
  83602379643, 83673763742, 83744446040, 83814426454, 83883704902, 83952281301, 84020155571, 84087327633, 84153797406, 84219564813,
  84284629776, 84348992218, 84412652063, 84475609237, 84537863665, 84599415275, 84660263994, 84720409751, 84779852476, 84838592100,
  84896628554, 84953961771, 85010591684, 85066518229, 85121741341, 85176260957, 85230077014, 85283189452, 85335598209, 85387303227,
  85438304447, 85488601811, 85538195263, 85587084747, 85635270208, 85682751593, 85729528848, 85775601921, 85820970761, 85865635317,
  85909595540, 85952851380, 85995402789, 86037249719, 86078392123, 86118829955, 86158563170, 86197591722, 86235915566, 86273534659,
  86310448956, 86346658415, 86382162992, 86416962646, 86451057334, 86484447014, 86517131644, 86549111182, 86580385588, 86610954819,
  86640818834, 86669977592, 86698431051, 86726179169, 86753221904, 86779559214, 86805191056, 86830117386, 86854338161, 86877853337,
  86900662868, 86922766708, 86944164811, 86964857129, 86984843613, 87004124214, 87022698881, 87040567561, 87057730200, 87074186743,
  87089937134, 87104981313, 87119319220, 87132950792, 87145875964, 87158094670, 87169606839, 87180412400, 87190511277, 87199903393,
  87208588667, 87216567014, 87223838346, 87230402572, 87236259596, 87241409318, 87245851634, 87249586435, 87252613607, 87254933030,
  87256544579, 87257448122, 87257643521, 87257130630, 87255909296, 87253979358, 87251340667, 87247993089, 87243936506, 87239170813,
  87233695917, 87227511736, 87220618200, 87213015251, 87204702842, 87195680936, 87185949509, 87175508546, 87164358043, 87152498006,
  87139928452, 87126649408, 87112660909, 87097963000, 87082555736, 87066439182, 87049613409, 87032078500, 87013834544, 86994881640,
  86975219896, 86954849427, 86933770358, 86911982819, 86889486950, 86866282896, 86842370810, 86817750853, 86792423190, 86766387995,
  86739645448, 86712195735, 86684039047, 86655175583, 86625605546, 86595329145, 86564346596, 86532658119, 86500263939, 86467164287,
  86433359396, 86398849510, 86363634872, 86327715730, 86291092336, 86253764947, 86215733824, 86176999230, 86137561432, 86097420702,
  86056577313, 86015031542, 85972783668, 85929833974, 85886182745, 85841830268, 85796776832, 85751022729, 85704568252, 85657413695,
  85609559355, 85561005530, 85511752518, 85461800620, 85411150136, 85359801368, 85307754618, 85255010188, 85201568381, 85147429500,
  85092593847, 85037061725, 84980833435, 84923909279, 84866289557, 84807974572, 84748964630, 84689260037, 84628861096, 84567768109,
  84505981375, 84443501190, 84380327848, 84316461640, 84251902857, 84186651787, 84120708713, 84054073916, 83986747673, 83918730255,
  83850021930, 83780622962, 83710533610, 83639754129, 83568284767, 83496125768, 83423277371, 83349739808, 83275513307, 83200598088,
  83124994369, 83048702360, 82971722264, 82894054277, 82815698589, 82736655380, 82656924824, 82576507086, 82495402323, 82413610684,
  82331132307, 82247967323, 82164115852, 82079578005, 81994353883, 81908443576, 81821847165, 81734564718, 81646596292, 81557941932,
  81468601671, 81378575529, 81287863513, 81196465618, 81104381823, 81011612093, 80918156379, 80824014616, 80729186723, 80633672604,
  80537472145, 80440585214, 80343011661, 80244751318, 80145803997, 80046169490, 79945847568, 79844837981, 79743140456, 79640754696,
  79537680379, 79433917158, 79329464660, 79224322483, 79118490196, 79011967337, 78904753414, 78796847899, 78688250230, 78578959807,
  78468975991, 78358298100, 78246925409, 78134857144, 78022092482, 77908630545, 77794470395, 77679611032, 77564051385, 77447790308,
  77330826568, 77213158837, 77094785676, 76975705515, 76855920232, 76735432048, 76614243333, 76492355883, 76369771474, 76246491835,
  76122518699, 75997853778, 75872498763, 75746455322, 75619725078, 75492309658, 75364210667, 75235429690, 75105968291, 74975827985,
  74845010238, 74713516551, 74581348458, 74448507361, 74314994613, 74180811658, 74045959890, 73910440710, 73774255638, 73637405975,
  73499892971, 73361717884, 73222882008, 73083386557, 72943232724, 72802421680, 72660954575, 72518832536, 72376056699, 72232628178,
  72088548036, 71943817312, 71798437056, 71652408294, 71505732094, 71358409438, 71210441191, 71061828258, 70912571522, 70762672399,
  70612131264, 70460948965, 70309126327, 70156664152, 70003563219, 69849824284, 69695448079, 69540435314, 69384786640, 69228502718,
  69071584187, 68914031660, 68755845728, 68597026957, 68437575851, 68277492926, 68116778675, 67955433564, 67793458035, 67630852466,
  67467617248, 67303752746, 67139259298, 66974137217, 66808386789, 66642008273, 66475001901, 66307367836, 66139106255, 65970217308,
  65800701116, 65630557772, 65459787339, 65288390370, 65116367821, 64943719569, 64770445547, 64596545569, 64422019419, 64246866938,
  64071087844, 63894681823, 63717649090, 63539989259, 63361701910, 63182786589, 63003242806, 62823070035, 62642267713, 62460835343,
  62278772286, 62096077866, 61912751366, 61728792138, 61544199384, 61358972265, 61173110010, 60986611694, 60799476688, 60611704089,
  60423292833, 60234241808, 60044549854, 59854215761, 59663238393, 59471616438, 59279348529, 59086433246, 58892869112, 58698654727,
  58503788496, 58308268765, 58112093817, 57915262073, 57717771792, 57519620855, 57320807396, 57121329404, 56921184658, 56720371105,
  56518886348, 56316728213, 56113894098, 55910381543, 55706187930, 55501310536, 55295746557, 55089493063, 54882546991, 54674905183,
  54466564360, 54257521117, 54047771929, 53837313099, 53626140930, 53414251417, 53201640391, 52988303509, 52774236241, 52559433857,
  52343891421, 52127603766, 51910565488, 51692770920, 51474214184, 51254889011, 51034788802, 50813906600, 50592235051, 50369766368,
  50146492284, 49922403996, 49697492126, 49471746573, 49245156459, 49017710005, 48789394375, 48560195484, 48330097709, 48099083536,
  47867133024, 47634222139, 47400921713, 47167291585, 46933359001, 46699029539, 46464301397, 46229168487, 45993633233, 45757693776,
  45521348235, 45284594711, 45047426896, 44809847241, 44571853785, 44333444546, 44094617523, 43855366171, 43615683860, 43375577632,
  43135054614, 42894094195, 42652689516, 42410857124, 42168590128, 41925891067, 41682781630, 41439226042, 41195217159, 40950757473,
  40705854411, 40460495768, 40214679114, 39968401981, 39721661891, 39474456324, 39226787835, 38978653874, 38730046688, 38480963621,
  38231407261, 37981374919, 37730874516, 37479892669, 37228410392, 36976435623, 36723965479, 36471090652, 36217636839, 35963684324,
  35709230091, 35454271085, 35198804207, 34942826316, 34686334227, 34429324711, 34171788589, 33913728446, 33655140910, 33396022560,
  33136369925, 32876179483, 32615441467, 32354158447, 32092326737, 31829942607, 31567002246, 31303495328, 31039424407, 30774785516,
  30509574594, 30243787529, 29977420142, 29710468184, 29442927335, 29174786276, 28906047475, 28636706389, 28366758394, 28096198785,
  27825022775, 27553313265, 27281138628, 27008317519, 26734859546, 26460744423, 26185966644, 25910535990, 25634431367, 25357646975,
  25080271924, 24802205015, 24523440060, 24243970776, 23963790718, 23682893323, 23401271906, 23118936756, 22835863703, 22552045616,
  22267475171, 21982162914, 21696083156, 21409228097, 21121608436, 20833197224, 20544043645, 20254100829, 19963340509, 19671753668,
  19379331017, 19086063048, 18791960858, 18496993523, 18201150748, 17904421978, 17606796319, 17308285066, 17008854191, 16708491821,
  16407185750, 16104957703, 15801778511, 15497582773, 15192411017, 14886236750, 14579022835, 14270795109, 13961493388, 13651153071,
  13339699736, 13027154557, 12713488713, 12398681350, 12082716527, 11765569936, 11447216064, 11127635975, 10806805994, 10484701579,
  10161298958, 9836565771, 9510497929, 9183040044, 8854160227, 8523824852, 8191998115, 7858641742, 7523715869, 7187176848,
  6848979151, 6509073327, 6167417803, 5823940575, 5478579687, 5131267931, 4781931581, 4430489711, 4076853620, 3720924421,
  3362596163, 3001737275, 2638206194, 2271840050, 1902448235, 1529806795, 1153641922, 773618255, 389308166, 0]

private def c170_m0 : List Nat :=
[0, 307819518, 615035370, 921647500, 1227655855, 1533060380, 1837861021, 2142057725, 2445650438, 2748639106,
  3051023675, 3352804092, 3653980304, 3954552258, 4254519900, 4553883178, 4852642040, 5150796432, 5448346302, 5745291598,
  6041632268, 6337368259, 6632499519, 6927025997, 7220947641, 7514264400, 7806976221, 8099083054, 8390584848, 8681481551,
  8971773113, 9261459482, 9550540608, 9839016441, 10126886930, 10414152025, 10700811675, 10986865831, 11272314443, 11557157461,
  11841394835, 12125026516, 12408052455, 12690472602, 12972286909, 13253495326, 13534097805, 13814094297, 14093484753, 14372269125,
  14650447364, 14928019423, 15204985254, 15481344808, 15757098038, 16032244897, 16306785336, 16580719309, 16854046769, 17126767668,
  17398881960, 17670389598, 17941290535, 18211584725, 18481272121, 18750352678, 19018826349, 19286693089, 19553952852, 19820605592,
  20086651264, 20352089823, 20616921223, 20881145420, 21144762369, 21407772025, 21670174344, 21931969281, 22193156793, 22453736835,
  22713709364, 22973074336, 23231831707, 23489981434, 23747523474, 24004457784, 24260784321, 24516503042, 24771613905, 25026116868,
  25280011888, 25533298923, 25785977932, 26038048873, 26289511704, 26540366384, 26790612872, 27040251127, 27289281109, 27537702776,
  27785516089, 28032721007, 28279317490, 28525305498, 28770684992, 29015455932, 29259618279, 29503171994, 29746117037, 29988453370,
  30230180955, 30471299753, 30711809726, 30951710836, 31191003045, 31429686316, 31667760611, 31905225893, 32142082125, 32378329270,
  32613967292, 32848996154, 33083415820, 33317226253, 33550427418, 33783019280, 34015001802, 34246374950, 34477138688, 34707292982,
  34936837797, 35165773098, 35394098851, 35621815022, 35848921577, 36075418483, 36301305705, 36526583211, 36751250967, 36975308940,
  37198757098, 37421595408, 37643823837, 37865442354, 38086450926, 38306849521, 38526638108, 38745816655, 38964385131, 39182343504,
  39399691744, 39616429819, 39832557700, 40048075355, 40262982754, 40477279867, 40690966664, 40904043116, 41116509192, 41328364863,
  41539610099, 41750244871, 41960269150, 42169682907, 42378486113, 42586678738, 42794260755, 43001232134, 43207592848, 43413342867,
  43618482164, 43823010710, 44026928477, 44230235437, 44432931563, 44635016826, 44836491199, 45037354654, 45237607163, 45437248699,
  45636279235, 45834698743, 46032507196, 46229704567, 46426290829, 46622265955, 46817629918, 47012382692, 47206524250, 47400054565,
  47592973611, 47785281361, 47976977790, 48168062871, 48358536578, 48548398885, 48737649767, 48926289198, 49114317152, 49301733604,
  49488538528, 49674731900, 49860313694, 50045283886, 50229642451, 50413389364, 50596524601, 50779048138, 50960959950, 51142260013,
  51322948304, 51503024799, 51682489475, 51861342308, 52039583276, 52217212355, 52394229523, 52570634757, 52746428035, 52921609335,
  53096178635, 53270135913, 53443481148, 53616214318, 53788335403, 53959844382, 54130741234, 54301025938, 54470698475, 54639758825,
  54808206968, 54976042885, 55143266557, 55309877965, 55475877090, 55641263914, 55806038419, 55970200587, 56133750401, 56296687843,
  56459012897, 56620725545, 56781825772, 56942313561, 57102188896, 57261451762, 57420102144, 57578140027, 57735565396, 57892378236,
  58048578534, 58204166276, 58359141449, 58513504039, 58667254034, 58820391421, 58972916188, 59124828323, 59276127815, 59426814652,
  59576888824, 59726350319, 59875199128, 60023435241, 60171058647, 60318069338, 60464467304, 60610252537, 60755425028, 60899984770,
  61043931754, 61187265973, 61329987420, 61472096087, 61613591968, 61754475057, 61894745348, 62034402835, 62173447513, 62311879376,
  62449698420, 62586904639, 62723498030, 62859478588, 62994846310, 63129601192, 63263743230, 63397272421, 63530188763, 63662492252,
  63794182886, 63925260663, 64055725581, 64185577638, 64314816832, 64443443161, 64571456625, 64698857221, 64825644949, 64951819808,
  65077381797, 65202330915, 65326667161, 65450390534, 65573501034, 65695998661, 65817883414, 65939155293, 66059814297, 66179860425,
  66299293677, 66418114052, 66536321550, 66653916170, 66770897911, 66887266772, 67003022752, 67118165849, 67232696062, 67346613390,
  67459917830, 67572609380, 67684688037, 67796153798, 67907006660, 68017246619, 68126873671, 68235887812, 68344289036, 68452077338,
  68559252711, 68665815148, 68771764642, 68877101184, 68981824766, 69085935377, 69189433008, 69292317648, 69394589286, 69496247910,
  69597293508, 69697726069, 69797545580, 69896752029, 69995345403, 70093325689, 70190692875, 70287446948, 70383587896, 70479115706,
  70574030365, 70668331861, 70762020182, 70855095316, 70947557252, 71039405978, 71130641483, 71221263757, 71311272790, 71400668571,
  71489451091, 71577620342, 71665176315, 71752119002, 71838448396, 71924164491, 72009267280, 72093756758, 72177632920, 72260895762,
  72343545280, 72425581472, 72507004336, 72587813870, 72668010074, 72747592948, 72826562492, 72904918709, 72982661601, 73059791172,
  73136307425, 73212210366, 73287500001, 73362176336, 73436239379, 73509689138, 73582525622, 73654748842, 73726358808, 73797355532,
  73867739027, 73937509307, 74006666386, 74075210279, 74143141003, 74210458574, 74277163011, 74343254332, 74408732557, 74473597706,
  74537849801, 74601488863, 74664514916, 74726927984, 74788728091, 74849915262, 74910489524, 74970450903, 75029799428, 75088535126,
  75146658027, 75204168161, 75261065558, 75317350250, 75373022269, 75428081647, 75482528418, 75536362616, 75589584275, 75642193431,
  75694190119, 75745574376, 75796346239, 75846505746, 75896052934, 75944987842, 75993310509, 76041020974, 76088119277, 76134605457,
  76180479555, 76225741612, 76270391668, 76314429765, 76357855943, 76400670244, 76442872709, 76484463380, 76525442298, 76565809505,
  76605565042, 76644708950, 76683241270, 76721162043, 76758471310, 76795169111, 76831255486, 76866730475, 76901594117, 76935846451,
  76969487514, 77002517344, 77034935978, 77066743452, 77097939801, 77128525060, 77158499262, 77187862440, 77216614626, 77244755849,
  77272286139, 77299205524, 77325514031, 77351211685, 77376298509, 77400774526, 77424639756, 77447894218, 77470537929, 77492570904,
  77513993156, 77534804697, 77555005535, 77574595676, 77593575124, 77611943881, 77629701946, 77646849316, 77663385983, 77679311938,
  77694627168, 77709331657, 77723425385, 77736908329, 77749780463, 77762041756, 77773692173, 77784731675, 77795160218, 77804977755,
  77814184232, 77822779592, 77830763771, 77838136700, 77844898304, 77851048502, 77856587207, 77861514324, 77865829751, 77869533378,
  77872625088, 77875104754, 77876972239, 77878227417, 77878870170, 77878900391, 77878317985, 77877122866, 77875314957, 77872894188,
  77869860498, 77866213833, 77861954148, 77857081404, 77851595571, 77845496625, 77838784550, 77831459337, 77823520983, 77814969493,
  77805804877, 77796027152, 77785636341, 77774632474, 77763015585, 77750785715, 77737942911, 77724487224, 77710418714, 77695737444,
  77680443482, 77664536902, 77648017782, 77630886204, 77613142256, 77594786029, 77575817618, 77556237123, 77536044647, 77515240298,
  77493824186, 77471796425, 77449157133, 77425906431, 77402044444, 77377571299, 77352487126, 77326792057, 77300486227, 77273569777,
  77246042846, 77217905577, 77189158113, 77159800601, 77129833189, 77099256027, 77068069265, 77036273057, 77003867556, 76970852917,
  76937229295, 76902996848, 76868155733, 76832706108, 76796648131, 76759981961, 76722707757, 76684825678, 76646335882, 76607238528,
  76567533774, 76527221778, 76486302697, 76444776686, 76402643901, 76359904497, 76316558626, 76272606440, 76228048088, 76182883719,
  76137113480, 76090737515, 76043755967, 75996168979, 75947976697, 75899179265, 75849776824, 75799769511, 75749157460, 75697940801,
  75646119660, 75593694159, 75540664420, 75487030560, 75432792691, 75377950921, 75322505352, 75266456082, 75209803203, 75152546802,
  75094686960, 75036223754, 74977157252, 74917487519, 74857214613, 74796338584, 74734859477, 74672777330, 74610092176, 74546804040,
  74482912940, 74418418886, 74353321880, 74287621915, 74221318977, 74154413042, 74086904077, 74018792041, 73950076882, 73880758539,
  73810836941, 73740312007, 73669183644, 73597451750, 73525116211, 73452176902, 73378633685, 73304486410, 73229734914, 73154379022,
  73078418544, 73001853278, 72924683007, 72846907498, 72768526505, 72689539765, 72609947000, 72529747915, 72448942197, 72367529515,
  72285509521, 72202881847, 72119646106, 72035801891, 71951348773, 71866286302, 71780614005, 71694331385, 71607437922, 71519933068,
  71431816249, 71343086864, 71253744282, 71163787842, 71073216851, 70982030583, 70890228276, 70797809131, 70704772309, 70611116930,
  70516842070, 70421946758, 70326429972, 70230290637, 70133527619, 70036139721, 69938125677, 69839484144, 69740213697, 69640312813,
  69539779863, 69438613084, 69336813924, 69234383811, 69131324517, 69027637964, 68923325508, 68818388484, 68712828186, 68606645914,
  68499842948, 68392420551, 68284379967, 68175722395, 68066449041, 67956561094, 67846059724, 67734946081, 67623221271, 67510886353,
  67397942423, 67284390612, 67170231923, 67055467312, 66940097827, 66824124470, 66707548252, 66590370305, 66472591544, 66354212837,
  66235235061, 66115659132, 65995485888, 65874716150, 65753350717, 65631390370, 65508835870, 65385687989, 65261947480, 65137615045,
  65012691367, 64887177139, 64761073036, 64634379774, 64507097987, 64379228192, 64250770952, 64121726808, 63992096833, 63861881066,
  63731080020, 63599694186, 63467724035, 63335170017, 63202032560, 63068312071, 62934008937, 62799123487, 62663656064, 62527606989,
  62390976561, 62253765057, 62115972731, 61977599779, 61838646411, 61699112813, 61558999149, 61418305559, 61277032121, 61135178929,
  60992746052, 60849733536, 60706141400, 60561969641, 60417218229, 60271887111, 60125976165, 59979485286, 59832414343, 59684763178,
  59536531606, 59387719415, 59238326883, 59088354687, 58937802434, 58786669791, 58634956305, 58482661496, 58329784942, 58176326101,
  58022284400, 57867659792, 57712451637, 57556659261, 57400281958, 57243318987, 57085769574, 56927632910, 56768908251, 56609594714,
  56449691382, 56289197298, 56128111573, 55966433173, 55804161024, 55641294120, 55477831304, 55313771715, 55149114220, 54983857528,
  54818000302, 54651541157, 54484478662, 54316811458, 54148538014, 53979656746, 53810166018, 53640064139, 53469349495, 53298020280,
  53126074631, 52953510622, 52780326467, 52606520220, 52432089560, 52257032418, 52081346583, 51905029638, 51728079331, 51550493070,
  51372268487, 51193402789, 51013893325, 50833737290, 50652931772, 50471473784, 50289360211, 50106587809, 49923153240, 49739053046,
  49554283647, 49368841342, 49182722263, 48995922540, 48808438000, 48620264307, 48431396953, 48241831245, 48051562294, 47860585004,
  47668894052, 47476483880, 47283348670, 47089482395, 46894878640, 46699530662, 46503431363, 46306573254, 46108948413, 45910548442,
  45711364413, 45511386825, 45310605461, 45109009329, 44906586546, 44703324176, 44499208043, 44294222442, 44088349790, 43881570090,
  43673859277, 43465760663, 43257272508, 43048454651, 42839334337, 42629817146, 42419901275, 42209580635, 41998857652, 41787730466,
  41576197196, 41364255943, 41151900398, 40939133013, 40725951828, 40512354860, 40298340108, 40083901027, 39869030986, 39653737029,
  39438026282, 39221878133, 39005285724, 38788265603, 38570810877, 38352924086, 38134626920, 37915883603, 37696686991, 37477039575,
  37256948784, 37036402412, 36815398029, 36593933166, 36372005347, 36149612051, 35926755832, 35703434142, 35479639227, 35255368431,
  35030624342, 34805404271, 34579716139, 34353546563, 34126876557, 33899714059, 33672056186, 33443993630, 33215352088, 32986211843,
  32756569881, 32526423145, 32295768538, 32064602918, 31832923100, 31600725855, 31368002004, 31134754131, 30900978865, 30666672786,
  30431832422, 30196454250, 29960528505, 29724057755, 29487038315, 29249466456, 29011338366, 28772643718, 28533385068, 28293558447,
  28053159796, 27812185002, 27570629885, 27328490198, 27085761620, 26842432831, 26598506300, 26353977484, 26108841759, 25863094420,
  25616730681, 25369833442, 25122471076, 24874462238, 24625816535, 24376513683, 24126548175, 23875929792, 23624637440, 23372665319,
  23120102539, 22866847901, 22612895217, 22358238204, 22102870417, 21846785293, 21589976146, 21332453267, 21074192484, 20815186668,
  20555428494, 20294928508, 20033661020, 19771618232, 19508810841, 19245211900, 18980870592, 18715740046, 18449791997, 18183017427,
  17915407047, 17646951349, 17377661430, 17107506365, 16836475860, 16564559361, 16291745972, 16018046990, 15743428385, 15467878285,
  15191384485, 14913968709, 14635601788, 14356218321, 14075858836, 13794496839, 13512095195, 13228679740, 12944190289, 12658662242,
  12372021177, 12084288268, 11795434694, 11505439602, 11214287050, 10921952730, 10628411129, 10333643311, 10037625601, 9740333456,
  9441743106, 9141822190, 8840566619, 8537921005, 8233853458, 7928330354, 7621315887, 7312771785, 7002658183, 6690931433,
  6377546007, 6062452453, 5745609199, 5426944242, 5106395624, 4783896139, 4459372059, 4132742460, 3803918639, 3472801711,
  3139285724, 2803239107, 2464520297, 2122966424, 1778386880, 1430557711, 1079205109, 723993713, 364495895, 0]

private def c170_out : List Nat :=
[0, 305657203, 610713158, 915167830, 1219021183, 1522273181, 1824923790, 2126972974, 2428420698, 2729266927,
  3029511626, 3329154759, 3628196292, 3926636191, 4224474420, 4521710945, 4818345732, 5114378746, 5409809953, 5704639318,
  5998866807, 6292492386, 6585516022, 6877937680, 7169757326, 7460974927, 7751590449, 8041603858, 8331015121, 8619824204,
  8908031074, 9195635697, 9482638041, 9769038072, 10054835757, 10340031064, 10624623959, 10908614410, 11192002384, 11474787848,
  11756970770, 12038551117, 12319528857, 12599903957, 12879676386, 13158846111, 13437413100, 13715377322, 13992738744, 14269497335,
  14545653062, 14821205895, 15096155801, 15370502750, 15644246710, 15917387649, 16189925537, 16461860342, 16733192034, 17003920581,
  17274045953, 17543568119, 17812487048, 18080802710, 18348515075, 18615624112, 18882129791, 19148032081, 19413330953, 19678026377,
  19942118322, 20205606759, 20468491659, 20730772992, 20992450728, 21253524838, 21513995293, 21773862063, 22033125120, 22291784435,
  22549839979, 22807291723, 23064139638, 23320383696, 23576023869, 23831060128, 24085492446, 24339320794, 24592545144, 24845165469,
  25097181740, 25348593931, 25599402013, 25849605960, 26099205744, 26348201338, 26596592715, 26844379848, 27091562711, 27338141277,
  27584115519, 27829485411, 28074250927, 28318412041, 28561968726, 28804920957, 29047268708, 29289011954, 29530150669, 29770684828,
  30010614406, 30249939377, 30488659717, 30726775401, 30964286404, 31201192702, 31437494270, 31673191084, 31908283120, 32142770354,
  32376652762, 32609930321, 32842603007, 33074670796, 33306133665, 33536991591, 33767244551, 33996892522, 34225935482, 34454373408,
  34682206277, 34909434067, 35136056756, 35362074321, 35587486741, 35812293994, 36036496058, 36260092912, 36483084535, 36705470905,
  36927252001, 37148427802, 37368998287, 37588963435, 37808323226, 38027077639, 38245226654, 38462770250, 38679708407, 38896041106,
  39111768326, 39326890048, 39541406251, 39755316916, 39968622024, 40181321555, 40393415490, 40604903810, 40815786496, 41026063528,
  41235734887, 41444800555, 41653260513, 41861114742, 42068363223, 42275005938, 42481042868, 42686473995, 42891299300, 43095518764,
  43299132369, 43502140097, 43704541930, 43906337849, 44107527836, 44308111873, 44508089941, 44707462022, 44906228099, 45104388153,
  45301942166, 45498890120, 45695231997, 45890967778, 46086097446, 46280620984, 46474538373, 46667849595, 46860554633, 47052653468,
  47244146083, 47435032461, 47625312583, 47814986432, 48004053991, 48192515242, 48380370168, 48567618751, 48754260974, 48940296819,
  49125726270, 49310549309, 49494765920, 49678376085, 49861379788, 50043777012, 50225567740, 50406751956, 50587329643, 50767300784,
  50946665364, 51125423366, 51303574774, 51481119573, 51658057746, 51834389278, 52010114153, 52185232356, 52359743871, 52533648684,
  52706946779, 52879638142, 53051722758, 53223200612, 53394071690, 53564335978, 53733993461, 53903044126, 54071487959, 54239324947,
  54406555076, 54573178334, 54739194707, 54904604182, 55069406748, 55233602391, 55397191100, 55560172862, 55722547666, 55884315501,
  56045476355, 56206030217, 56365977076, 56525316922, 56684049745, 56842175534, 56999694279, 57156605971, 57312910600, 57468608157,
  57623698633, 57778182019, 57932058307, 58085327489, 58237989556, 58390044501, 58541492317, 58692332996, 58842566532, 58992192917,
  59141212146, 59289624212, 59437429109, 59584626831, 59731217373, 59877200730, 60022576897, 60167345869, 60311507642, 60455062211,
  60598009573, 60740349724, 60882082660, 61023208378, 61163726876, 61303638150, 61442942198, 61581639018, 61719728608, 61857210966,
  61994086090, 62130353979, 62266014631, 62401068046, 62535514222, 62669353159, 62802584857, 62935209315, 63067226533, 63198636511,
  63329439250, 63459634750, 63589223011, 63718204034, 63846577819, 63974344367, 64101503680, 64228055758, 64354000602, 64479338214,
  64604068594, 64728191744, 64851707665, 64974616359, 65096917827, 65218612070, 65339699089, 65460178886, 65580051461, 65699316816,
  65817974952, 65936025869, 66053469569, 66170306052, 66286535318, 66402157368, 66517172201, 66631579818, 66745380218, 66858573400,
  66971159363, 67083138106, 67194509626, 67305273922, 67415430991, 67524980831, 67633923437, 67742258806, 67849986933, 67957107813,
  68063621439, 68169527806, 68274826906, 68379518731, 68483603272, 68587080519, 68689950463, 68792213093, 68893868397, 68994916365,
  69095356984, 69195190242, 69294416126, 69393034624, 69491045723, 69588449410, 69685245671, 69781434494, 69877015865, 69971989771,
  70066356198, 70160115134, 70253266566, 70345810481, 70437746866, 70529075709, 70619796999, 70709910723, 70799416870, 70888315429,
  70976606390, 71064289742, 71151365476, 71237833582, 71323694052, 71408946877, 71493592050, 71577629563, 71661059410, 71743881585,
  71826096083, 71907702899, 71988702030, 72069093471, 72148877220, 72228053276, 72306621637, 72384582302, 72461935272, 72538680547,
  72614818130, 72690348023, 72765270229, 72839584753, 72913291599, 72986390773, 73058882282, 73130766132, 73202042332, 73272710891,
  73342771819, 73412225126, 73481070823, 73549308923, 73616939438, 73683962383, 73750377772, 73816185620, 73881385944, 73945978761,
  74009964088, 74073341944, 74136112348, 74198275321, 74259830883, 74320779056, 74381119862, 74440853324, 74499979466, 74558498313,
  74616409889, 74673714221, 74730411335, 74786501258, 74841984017, 74896859641, 74951128159, 75004789601, 75057843997, 75110291378,
  75162131775, 75213365220, 75263991745, 75314011383, 75363424167, 75412230131, 75460429309, 75508021735, 75555007444, 75601386471,
  75647158851, 75692324620, 75736883813, 75780836466, 75824182615, 75866922296, 75909055546, 75950582400, 75991502894, 76031817065,
  76071524948, 76110626579, 76149121993, 76187011226, 76224294312, 76260971287, 76297042184, 76332507037, 76367365880, 76401618745,
  76435265665, 76468306671, 76500741793, 76532571062, 76563794507, 76594412156, 76624424037, 76653830176, 76682630598, 76710825328,
  76738414388, 76765397800, 76791775584, 76817547758, 76842714340, 76867275346, 76891230790, 76914580683, 76937325037, 76959463859,
  76980997156, 77001924932, 77022247189, 77041963927, 77061075143, 77079580831, 77097480984, 77114775591, 77131464638, 77147548108,
  77163025982, 77177898236, 77192164844, 77205825775, 77218880996, 77231330468, 77243174150, 77254411995, 77265043952, 77275069966,
  77284489977, 77293303919, 77301511721, 77309113307, 77316108594, 77322497494, 77328279911, 77333455743, 77338024881, 77341987208,
  77345342598, 77348090916, 77350232019, 77351765771, 77352692047, 77353010733, 77352721725, 77351824930, 77350320261, 77348207641,
  77345487000, 77342158276, 77338221414, 77333676369, 77328523100, 77322761576, 77316391771, 77309413668, 77301827255, 77293632527,
  77284829486, 77275418140, 77265398502, 77254770593, 77243534439, 77231690071, 77219237526, 77206176846, 77192508081, 77178231285,
  77163346517, 77147853840, 77131753323, 77115045039, 77097729065, 77079805483, 77061274378, 77042135840, 77022389962, 77002036841,
  76981076578, 76959509277, 76937335046, 76914553995, 76891166239, 76867171895, 76842571082, 76817363923, 76791550542, 76765131069,
  76738105634, 76710474368, 76682237405, 76653394880, 76623946931, 76593893697, 76563235318, 76531971937, 76500103696, 76467630740,
  76434553214, 76400871263, 76366585035, 76331694676, 76296200334, 76260102157, 76223400293, 76186094890, 76148186096, 76109674058,
  76070558923, 76030840838, 75990519949, 75949596401, 75908070338, 75865941903, 75823211238, 75779878484, 75735943779, 75691407261,
  75646269064, 75600529323, 75554188169, 75507245733, 75459702152, 75411557557, 75362812078, 75313465841, 75263518968, 75212971579,
  75161823788, 75110075707, 75057727445, 75004779108, 74951230797, 74897082609, 74842334634, 74786986959, 74731039665, 74674492827,
  74617346515, 74559600794, 74501255722, 74442311352, 74382767730, 74322624896, 74261882883, 74200541718, 74138601421, 74076062007,
  74012923483, 73949185847, 73884849089, 73819913192, 73754378130, 73688243868, 73621510361, 73554177557, 73486245393, 73417713796,
  73348582684, 73278851964, 73208521532, 73137591275, 73066061068, 72993930774, 72921200243, 72847869315, 72773937815, 72699405557,
  72624272340, 72548537951, 72472202160, 72395264725, 72317725387, 72239583873, 72160839893, 72081493140, 72001543291, 71920990004,
  71839832919, 71758071657, 71675705820, 71592734988, 71509158723, 71424976563, 71340188025, 71254792600, 71168789756, 71082178935,
  70994959552, 70907130995, 70818692621, 70729643759, 70639983704, 70549711719, 70458827031, 70367328830, 70275216267, 70182488451,
  70089144446, 69995183270, 69900603891, 69805405222, 69709586119, 69613145374, 69516081709, 69418393772, 69320080125, 69221139236,
  69121569465, 69021369038, 68920539383, 68819081911, 68716998375, 68614290679, 68510960160, 68407008136, 68302435883, 68197244681,
  68091435795, 67985010468, 67877969927, 67770315354, 67662047939, 67553168852, 67443679245, 67333580252, 67222872962, 67111558418,
  66999637698, 66887111917, 66773982060, 66660249068, 66545913973, 66430977759, 66315441422, 66199306077, 66082572624, 65965241914,
  65847314809, 65728792209, 65609674938, 65489963799, 65369659576, 65248763035, 65127274923, 65005195996, 64882526991, 64759268595,
  64635421477, 64510986315, 64385963769, 64260354540, 64134159248, 64007378396, 63880012532, 63752062183, 63623528406, 63494411228,
  63364711147, 63234428640, 63103564165, 62972118157, 62840091031, 62707483181, 62574294979, 62440526741, 62306178796, 62171251453,
  62035744997, 61899659692, 61762995779, 61625753441, 61487932874, 61349534252, 61210557726, 61071003424, 60930871411, 60790161768,
  60648874552, 60507009796, 60364567507, 60221547670, 60077950243, 59933775159, 59789022286, 59643691507, 59497782678, 59351295629,
  59204230164, 59056586059, 58908363580, 58759563394, 58610185095, 58460228338, 58309692660, 58158577569, 58006882632, 57854607296,
  57701750977, 57548313617, 57394294564, 57239693134, 57084508610, 56928740241, 56772387241, 56615448791, 56457924135, 56299812382,
  56141112602, 55981823829, 55821945164, 55661475562, 55500413939, 55338759279, 55176510415, 55013666475, 54850226317, 54686188640,
  54521552096, 54356315291, 54190476784, 54024035208, 53856989020, 53689336628, 53521076385, 53352206592, 53182725624, 53012631668,
  52841922849, 52670597234, 52498653027, 52326088272, 52152900640, 51979088053, 51804648290, 51629578925, 51453877698, 51277542008,
  51100569478, 50922957307, 50744702835, 50565803248, 50386255626, 50206056973, 50025204166, 49843693952, 49661522984, 49478687798,
  49295184803, 49111010292, 48926160388, 48740631212, 48554418584, 48367518160, 48179925423, 47991635674, 47802644014, 47612945340,
  47422534322, 47231405393, 47039552728, 46846970292, 46653651662, 46459590088, 46264778465, 46069209296, 45872874651, 45675766126,
  45477874784, 45279191118, 45079704903, 44879405140, 44678279939, 44476316357, 44273500210, 44069815787, 43865245497, 43659769336,
  43453363233, 43246569329, 43039385884, 42831872737, 42624057134, 42415844654, 42207233493, 41998217564, 41788799291, 41578976815,
  41368748255, 41158111712, 40947060878, 40735598204, 40523721729, 40311429472, 40098719430, 39885585059, 39672019729, 39458030482,
  39243624445, 39028781007, 38813493309, 38597777898, 38381627883, 38165045803, 37948053347, 37730614740, 37512722838, 37294380133,
  37075594052, 36856352390, 36636652717, 36416492565, 36195869456, 35974780870, 35753229362, 35531212382, 35308722177, 35085756091,
  34862316712, 34638401351, 34414017929, 34189153063, 33963787767, 33737929979, 33511576816, 33284818970, 33057482138, 32829646604,
  32601309352, 32372467327, 32143117430, 31913256520, 31682881412, 31451988877, 31220569736, 30988626574, 30756156019, 30523154650,
  30289618996, 30055545535, 29820924500, 29585758461, 29350043732, 29113776583, 28876953203, 28639563266, 28401609326, 28163087416,
  27923993475, 27684323391, 27444072985, 27203238008, 26961814140, 26719790062, 26477168242, 26233944137, 25990113123, 25745670495,
  25500611466, 25255018937, 25008961281, 24762257153, 24514916161, 24266918019, 24018257221, 23768943548, 23518955906, 23268288495,
  23017030425, 22765080497, 22512432523, 22259080220, 22005017143, 21750236729, 21494732293, 21238514124, 20981558052, 20723856946,
  20465403482, 20206208206, 19946245429, 19685507351, 19424004671, 19161710440, 18898673842, 18634848007, 18370204668, 18104734808,
  17838429138, 17571278150, 17303292941, 17034442587, 16764716793, 16494105004, 16222596326, 15950202054, 15676888160, 15402642771,
  15127453681, 14851342615, 14574280404, 14296201647, 14017146872, 13737089586, 13455992652, 13173881907, 12890697167, 12606473831,
  12321137477, 12034709279, 11747160416, 11458470034, 11168622192, 10877592582, 10585355691, 10291892583, 9997179583, 9701192149,
  9403906509, 9105290303, 8805339442, 8503998538, 8201235702, 7897017308, 7591307552, 7284068160, 6975259268, 6664837228,
  6352756512, 6038967669, 5723429126, 5406068879, 5086824972, 4765630197, 4442410828, 4117085939, 3789566829, 3459754611,
  3127543334, 2792801427, 2455387327, 2115138164, 1771863330, 1425338871, 1075290979, 721384293, 363191185, 0]

private def c171_out : List Nat :=
[0, 302612559, 604628435, 906047609, 1206870061, 1507095772, 1806724722, 2105756893, 2404192265, 2702030819,
  2999272536, 3295917396, 3591965381, 3887416472, 4182270649, 4476527894, 4770188187, 5063251510, 5355717844, 5647587170,
  5938859470, 6229534724, 6519612914, 6809094022, 7097978028, 7386264914, 7673954662, 7961047253, 8247542668, 8533440889,
  8818741897, 9103445674, 9387552202, 9671061462, 9953973436, 10236288106, 10518005454, 10799125461, 11079648109, 11359573380,
  11638901256, 11917631719, 12195764751, 12473300334, 12750238450, 13026579081, 13302322209, 13577467817, 13852015886, 14125966399,
  14399319338, 14672074685, 14944232423, 15215792534, 15486755001, 15757119806, 16026886932, 16296056361, 16564628076, 16832602059,
  17099978294, 17366756763, 17632937448, 17898520333, 18163505400, 18427892633, 18691682014, 18954873527, 19217467154, 19479462879,
  19740860685, 20001660555, 20261862473, 20521466421, 20780472384, 21038880344, 21296690285, 21553902191, 21810516046, 22066531833,
  22321949536, 22576769138, 22830990624, 23084613978, 23337639183, 23590066224, 23841895085, 24093125749, 24343758202, 24593792427,
  24843228409, 25092066133, 25340305583, 25587946744, 25834989600, 26081434136, 26327280337, 26572528188, 26817177674, 27061228780,
  27304681491, 27547535792, 27789791668, 28031449105, 28272508089, 28512968605, 28752830638, 28992094174, 29230759199, 29468825699,
  29706293660, 29943163068, 30179433908, 30415106167, 30650179832, 30884654888, 31118531322, 31351809121, 31584488271, 31816568759,
  32048050572, 32278933696, 32509218119, 32738903827, 32967990807, 33196479047, 33424368534, 33651659255, 33878351198, 34104444350,
  34329938699, 34554834232, 34779130937, 35002828802, 35225927815, 35448427964, 35670329236, 35891631620, 36112335104, 36332439677,
  36551945326, 36770852040, 36989159808, 37206868618, 37423978458, 37640489317, 37856401184, 38071714048, 38286427897, 38500542720,
  38714058506, 38926975244, 39139292923, 39351011532, 39562131060, 39772651496, 39982572829, 40191895048, 40400618142, 40608742101,
  40816266913, 41023192568, 41229519054, 41435246361, 41640374478, 41844903394, 42048833098, 42252163579, 42454894827, 42657026830,
  42858559577, 43059493057, 43259827260, 43459562174, 43658697788, 43857234091, 44055171071, 44252508718, 44449247021, 44645385968,
  44840925548, 45035865750, 45230206562, 45423947974, 45617089974, 45809632551, 46001575693, 46192919389, 46383663628, 46573808399,
  46763353690, 46952299490, 47140645788, 47328392572, 47515539832, 47702087556, 47888035732, 48073384350, 48258133398, 48442282865,
  48625832741, 48808783014, 48991133672, 49172884705, 49354036103, 49534587854, 49714539947, 49893892371, 50072645116, 50250798172,
  50428351527, 50605305171, 50781659094, 50957413285, 51132567734, 51307122431, 51481077366, 51654432529, 51827187910, 51999343500,
  52170899289, 52341855267, 52512211425, 52681967753, 52851124243, 53019680885, 53187637671, 53354994591, 53521751637, 53687908801,
  53853466075, 54018423450, 54182780918, 54346538471, 54509696102, 54672253803, 54834211567, 54995569387, 55156327255, 55316485165,
  55476043110, 55635001084, 55793359080, 55951117092, 56108275114, 56264833141, 56420791167, 56576149186, 56730907194, 56885065185,
  57038623155, 57191581099, 57343939012, 57495696891, 57646854731, 57797412529, 57947370281, 58096727984, 58245485634, 58393643229,
  58541200766, 58688158242, 58834515655, 58980273002, 59125430282, 59269987493, 59413944633, 59557301701, 59700058695, 59842215615,
  59983772460, 60124729229, 60265085921, 60404842536, 60543999074, 60682555535, 60820511920, 60957868228, 61094624460, 61230780617,
  61366336699, 61501292707, 61635648643, 61769404507, 61902560301, 62035116026, 62167071684, 62298427276, 62429182804, 62559338269,
  62688893674, 62817849020, 62946204309, 63073959543, 63201114724, 63327669854, 63453624935, 63578979969, 63703734958, 63827889904,
  63951444809, 64074399675, 64196754503, 64318509295, 64439664053, 64560218778, 64680173472, 64799528135, 64918282769, 65036437374,
  65153991951, 65270946500, 65387301021, 65503055515, 65618209980, 65732764416, 65846718822, 65960073196, 66072827536, 66184981839,
  66296536103, 66407490325, 66517844501, 66627598626, 66736752695, 66845306702, 66953260642, 67060614507, 67167368289, 67273521980,
  67379075570, 67484029049, 67588382406, 67692135630, 67795288709, 67897841630, 67999794381, 68101146949, 68201899320, 68302051481,
  68401603417, 68500555115, 68598906560, 68696657738, 68793808634, 68890359234, 68986309523, 69081659488, 69176409113, 69270558385,
  69364107290, 69457055813, 69549403941, 69641151661, 69732298960, 69822845825, 69912792244, 70002138204, 70090883694, 70179028703,
  70266573220, 70353517234, 70439860736, 70525603717, 70610746168, 70695288080, 70779229446, 70862570259, 70945310512, 71027450200,
  71108989317, 71189927859, 71270265821, 71350003201, 71429139996, 71507676204, 71585611824, 71662946855, 71739681298, 71815815154,
  71891348425, 71966281113, 72040613221, 72114344753, 72187475714, 72260006110, 72331935947, 72403265232, 72473993972, 72544122177,
  72613649855, 72682577017, 72750903673, 72818629835, 72885755515, 72952280727, 73018205484, 73083529801, 73148253693, 73212377176,
  73275900266, 73338822981, 73401145339, 73462867359, 73523989060, 73584510463, 73644431588, 73703752456, 73762473089, 73820593510,
  73878113742, 73935033809, 73991353735, 74047073545, 74102193264, 74156712918, 74210632534, 74263952138, 74316671758, 74368791422,
  74420311158, 74471230995, 74521550961, 74571271086, 74620391400, 74668911933, 74716832714, 74764153775, 74810875145, 74856996856,
  74902518938, 74947441422, 74991764338, 75035487718, 75078611593, 75121135993, 75163060949, 75204386491, 75245112650, 75285239456,
  75324766938, 75363695126, 75402024049, 75439753735, 75476884213, 75513415510, 75549347653, 75584680669, 75619414583, 75653549420,
  75687085205, 75720021960, 75752359708, 75784098470, 75815238267, 75845779118, 75875721041, 75905064052, 75933808167, 75961953400,
  75989499764, 76016447270, 76042795927, 76068545743, 76093696724, 76118248873, 76142202194, 76165556686, 76188312347, 76210469172,
  76232027155, 76252986287, 76273346556, 76293107948, 76312270446, 76330834029, 76348798675, 76366164357, 76382931046, 76399098709,
  76414667310, 76429636808, 76444007159, 76457778314, 76470950222, 76483522825, 76495496061, 76506869865, 76517644164, 76527818882,
  76537393936, 76546369238, 76554744693, 76562520201, 76569695653, 76576270934, 76582245922, 76587620485, 76592394483, 76596567767,
  76600140197, 76603111641, 76605481977, 76607251093, 76608418888, 76608985271, 76608950156, 76608313468, 76607075138, 76605235104,
  76602793313, 76599749718, 76596104279, 76591856964, 76587007746, 76581556607, 76575503534, 76568848521, 76561591567, 76553732677,
  76545271864, 76536209144, 76526544540, 76516278081, 76505409800, 76493939736, 76481867934, 76469194444, 76455919321, 76442042623,
  76427564414, 76412484762, 76396803739, 76380521420, 76363637886, 76346153220, 76328067510, 76309380846, 76290093323, 76270205038,
  76249716091, 76228626587, 76206936632, 76184646336, 76161755811, 76138265172, 76114174535, 76089484022, 76064193754, 76038303855,
  76011814449, 75984725664, 75957037628, 75928750472, 75899864327, 75870379325, 75840295601, 75809613289, 75778332524, 75746453443,
  75713976183, 75680900881, 75647227674, 75612956700, 75578088097, 75542622003, 75506558555, 75469897890, 75432640145, 75394785455,
  75356333956, 75317285782, 75277641066, 75237399940, 75196562535, 75155128981, 75113099405, 75070473933, 75027252688, 74983435794,
  74939023370, 74894015536, 74848412417, 74802214133, 74755420801, 74708032536, 74660049449, 74611471646, 74562299231, 74512532304,
  74462170962, 74411215299, 74359665405, 74307521363, 74254783253, 74201451149, 74147525119, 74093005228, 74037891534, 73982184089,
  73925882940, 73868988128, 73811499686, 73753417643, 73694742020, 73635472832, 73575610088, 73515153790, 73454103934, 73392460506,
  73330223485, 73267392841, 73203968537, 73139950527, 73075338755, 73010133156, 72944333656, 72877940171, 72810952608, 72743370863,
  72675194821, 72606424357, 72537059336, 72467099609, 72396545017, 72325395388, 72253650537, 72181310267, 72108374367, 72034842614,
  71960714768, 71885990576, 71810669771, 71734752068, 71658237169, 71581124757, 71503414499, 71425106045, 71346199026, 71266693054,
  71186587722, 71105882602, 71024577248, 70942671189, 70860163934, 70777054968, 70693343751, 70609029718, 70524112276, 70438590807,
  70352464663, 70265733165, 70178395603, 70090451235, 70001899283, 69912738932, 69822969328, 69732589577, 69641598740, 69549995832,
  69457779818, 69364949610, 69271504061, 69177441963, 69082762040, 68987462939, 68891543225, 68795001368, 68697835731, 68600044547,
  68501629216, 68402591121, 68302931625, 68202652434, 68101755403, 68000241825, 67898112973, 67795370079, 67692014380, 67588047097,
  67483469431, 67378282566, 67272487642, 67166085806, 67059078187, 66951465897, 66843250028, 66734431629, 66625011703, 66514991289,
  66404371461, 66293153166, 66181337306, 66068924875, 65955916819, 65842314096, 65728117782, 65613328741, 65497947787, 65381975746,
  65265413481, 65148261780, 65030521412, 64912193126, 64793277653, 64673775704, 64553688002, 64433015251, 64311758104, 64189917196,
  64067493173, 63944486662, 63820898332, 63696728770, 63571978448, 63446647882, 63320737569, 63194248533, 63067180772, 62939534754,
  62811310926, 62682509716, 62553131530, 62423176754, 62292645753, 62161538870, 62029856394, 61897598627, 61764765848, 61631358316,
  61497376268, 61362819918, 61227689423, 61091984953, 60955706656, 60818854657, 60681429058, 60543429900, 60404857240, 60265711109,
  60125991516, 59985698446, 59844831858, 59703391688, 59561377846, 59418790177, 59275628541, 59131892773, 58987582681, 58842698046,
  58697238624, 58551204657, 58404596784, 58257414581, 58109657683, 57961325607, 57812417841, 57662933934, 57512873314, 57362235379,
  57211020050, 57059226658, 56906854501, 56753902845, 56600370923, 56446257933, 56291563038, 56136285468, 55980424315, 55823978635,
  55666947447, 55509329836, 55351124743, 55192331071, 55032947789, 54872973717, 54712407968, 54551249387, 54389496661, 54227148430,
  54064203289, 53900659785, 53736516539, 53571771999, 53406424562, 53240472572, 53073914320, 52906748172, 52738972305, 52570584837,
  52401583827, 52231967470, 52061733803, 51890880491, 51719405450, 51547306454, 51374581071, 51201227036, 51027241744, 50852622813,
  50677367440, 50501472962, 50324936562, 50147755319, 49969926236, 49791446189, 49612311926, 49432520101, 49252067251, 49070949788,
  48889164007, 48706706036, 48523572000, 48339757724, 48155258871, 47970070932, 47784189215, 47597608832, 47410324691, 47222331473,
  47033623625, 46844195338, 46654040592, 46463152982, 46271525779, 46079151899, 45886023869, 45692133786, 45497473275, 45302033431,
  45105804783, 44908777144, 44710939560, 44512280188, 44312786139, 44112443292, 43911236005, 43709146767, 43506155669, 43302238757,
  43097935775, 42893244992, 42688164668, 42482754642, 42277042160, 42070932801, 41864424761, 41657511953, 41450196801, 41242477446,
  41034352007, 40825818585, 40616870872, 40407511319, 40197737965, 39987548829, 39776941909, 39565910659, 39354448450, 39142562324,
  38930259408, 38717519091, 38504334514, 38290722224, 38076675330, 37862196371, 37647307036, 37431971550, 37216182769, 36999943185,
  36783260225, 36566121684, 36348525132, 36130468101, 35911948113, 35692962648, 35473514261, 35253600402, 35033213318, 34812350353,
  34591014095, 34369201855, 34146921554, 33924159809, 33700897634, 33477142967, 33252892925, 33028238201, 32803004491, 32577272078,
  32351037947, 32124299043, 31897052267, 31669294478, 31441022491, 31212233077, 30982917057, 30753077016, 30522709582, 30291811334,
  30060378801, 29828408461, 29595890547, 29362827629, 29129216021, 28895051994, 28660331735, 28425044919, 28189194101, 27952775312,
  27715784492, 27478217529, 27240070244, 27001338388, 26762017641, 26522096684, 26281577985, 26040457001, 25798729108, 25556389601,
  25313433693, 25069944285, 24825989750, 24581388743, 24336150872, 24090255851, 23843698174, 23596487623, 23348603102, 23100038812,
  22850883863, 22601037056, 22350492203, 22099243021, 21847283065, 21594605772, 21341204457, 21087089409, 20832236458, 20576638473,
  20320288130, 20063195975, 19805336319, 19546701362, 19287301803, 19027110693, 18766177216, 18504454502, 18241914284, 17978547545,
  17714344996, 17449297129, 17183415041, 16916667808, 16649045135, 16380536467, 16111130910, 15840839759, 15569628986, 15297486718,
  15024400749, 14750392804, 14475433714, 14199458078, 13922506424, 13644552259, 13365558446, 13085550822, 12804469203, 12522348988,
  12239115755, 11954790678, 11669344936, 11382757676, 11095012955, 10806086466, 10515952696, 10224592709, 9931982830, 9638098517,
  9342915998, 9046402913, 8748555173, 8449317391, 8148657676, 7846542403, 7542935768, 7237799497, 6931093726, 6622774807,
  6312797212, 6001111490, 5687676068, 5372418942, 5055278156, 4736186502, 4415070254, 4091848486, 3766432497, 3438723400,
  3108615244, 2775976458, 2440665479, 2102519437, 1761347724, 1416926387, 1068981616, 717178051, 361088064, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1009 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 879 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118855827 119777190 1000000 tailC_130_1024 879 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 829341317112 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    829341317112 * 921363 ^ 300 ≤ 18 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 18 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1009, (runPrimalTours 1009 130 1024 300 (gsInitList180 1009)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1009) (b := 130) (epsP := 1024) (s_sub_b := 879) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118855827) (bp := 119777190) (p := 921363) (q := 1000000)
    (D := 1000000000) (A := 829341317112) (B := 18) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1009 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 840) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1009 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 839) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1009 170 44000 3 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 839) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1009 170 44000 17 c169_out = c170_out := by
  have ha0 : runPrimalTours 1009 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1009 170 44000 17 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1009 170 44000 t c169_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 1009 170 44000 14 3 c169_out).trans
        ((congrArg (runPrimalTours 1009 170 44000 3) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1009 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 838) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1009 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1009 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 300833599 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1009 W14_D_FIN W14_EPS_172 (runCone 1009 w14OuterCone c171_out) = 300833599 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 300833599 D24 (78287689 * 78287689) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1009 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1009 1009 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1009 1009 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1009, (gsSchedUQ24_180 1009 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1009 w14OuterStages = (runPrimalTours 1009 171 W14_EPS_172 6 (runPrimalTours 1009 170 W14_EPS_172 17 (runPrimalTours 1009 169 W14_EPS_172 3 (runPrimalTours 1009 130 W14_EPS_PRE 300 (gsInitList180 1009))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1009 w14OuterStages = (runPrimalTours 1009 171 44000 6 (runPrimalTours 1009 170 44000 17 (runPrimalTours 1009 169 44000 3 (runPrimalTours 1009 130 1024 300 (gsInitList180 1009))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1009, (runPrimalTours 1009 169 44000 3 (runPrimalTours 1009 130 1024 300 (gsInitList180 1009))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 1009, (runPrimalTours 1009 170 44000 17 (runPrimalTours 1009 169 44000 3 (runPrimalTours 1009 130 1024 300 (gsInitList180 1009)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1009 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1009) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1009) (le_refl 1009)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1009) (le_refl 1009)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 300833599 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1009 W14_D_FIN W14_EPS_172
            (runCone 1009 w14OuterCone (gsSchedUQ24_180 1009 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1009 W14_D_FIN W14_EPS_172 (runCone 1009 w14OuterCone c171_out) := hmono_n
      _ = 300833599 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((300833599 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((78287689 * 78287689 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
