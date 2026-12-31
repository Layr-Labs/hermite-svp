import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 563` Hermite Multiplier (`gamma = 1486137 / 10000 = 148.613700`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x7 -> 171x2 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `167817458` (`gamma_exact = 148.613650 <= 148.613700`).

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
def W14_GAMMA_NUM : Nat := 1486137
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 7 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 22 W14_EPS_172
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
[0, 1419549056, 2834046336, 4243491840, 5647885568, 7047227520, 8441517696, 9830756096, 11214942720, 12594077568,
  13968160640, 15337191936, 16701171456, 18060099200, 19413975168, 20762799360, 22106571776, 23445292416, 24778961280, 26107578368,
  27431143680, 28749657216, 30063118976, 31371528960, 32674887168, 33973193600, 35266448256, 36554651136, 37837802240, 39115901568,
  40388949120, 41656944896, 42919888896, 44177781120, 45430621568, 46678410240, 47921147136, 49158832256, 50391465600, 51619047168,
  52841576960, 54059054976, 55271481216, 56478855680, 57681178368, 58878449280, 60070668416, 61257835776, 62439951360, 63617015168,
  64789027200, 65955987456, 67117895936, 68274752640, 69426557568, 70573310720, 71715012096, 72851661696, 73983259520, 75109805568,
  76231299840, 77347742336, 78459133056, 79565472000, 80666759168, 81762994560, 82854178176, 83940310016, 85021390080, 86097418368,
  87168394880, 88234319616, 89295192576, 90351013760, 91401783168, 92447500800, 93488166656, 94523780736, 95554343040, 96579853568,
  97600312320, 98615719296, 99626074496, 100631377920, 101631629568, 102626829440, 103616977536, 104602073856, 105582118400, 106557111168,
  107527052160, 108491941376, 109451778816, 110406564480, 111356298368, 112300980480, 113240610816, 114175189376, 115104716160, 116029191168,
  116948614400, 117862985856, 118772305536, 119676573440, 120575789568, 121469953920, 122359066496, 123243127296, 124122136320, 124996093568,
  125864999040, 126728852736, 127587654656, 128441404800, 129290103168, 130133749760, 130972344576, 131805887616, 132634378880, 133457818368,
  134276206080, 135089542016, 135897826176, 136701058560, 137499239168, 138292368000, 139080445056, 139863470336, 140641443840, 141414365568,
  142182235520, 142945053696, 143702820096, 144455534720, 145203197568, 145945808640, 146683367936, 147415875456, 148143331200, 148865735168,
  149583087360, 150295387776, 151002636416, 151704833280, 152401978368, 153094071680, 153781113216, 154463102976, 155140040960, 155811927168,
  156478761600, 157140544256, 157797275136, 158448954240, 159095581568, 159737157120, 160373680896, 161005152896, 161631573120, 162252941568,
  162869258240, 163480523136, 164086736256, 164687897600, 165284007168, 165875064960, 166461070976, 167042025216, 167617927680, 168188778368,
  168754577280, 169315324416, 169871019776, 170421663360, 170967255168, 171507795200, 172043283456, 172573719936, 173099104640, 173619437568,
  174134718720, 174644948096, 175150125696, 175650251520, 176145325568, 176635347840, 177120318336, 177600237056, 178075104000, 178544919168,
  179009682560, 179469394176, 179924054016, 180373662080, 180818218368, 181257722880, 181692175616, 182121576576, 182545925760, 182965223168,
  183379468800, 183788662656, 184192804736, 184591895040, 184985933568, 185374920320, 185758855296, 186137738496, 186511569920, 186880349568,
  187244077440, 187602753536, 187956377856, 188304950400, 188648471168, 188986940160, 189320357376, 189648722816, 189972036480, 190290298368,
  190603508480, 190911666816, 191214773376, 191512828160, 191805831168, 192093782400, 192376681856, 192654529536, 192927325440, 193195069568,
  193457761920, 193715402496, 193967991296, 194215528320, 194458013568, 194695447040, 194927828736, 195155158656, 195377436800, 195594663168,
  195806837760, 196013960576, 196216031616, 196413050880, 196605018368, 196791934080, 196973798016, 197150610176, 197322370560, 197489079168,
  197650736000, 197807341056, 197958894336, 198105395840, 198246845568, 198383243520, 198514589696, 198640884096, 198762126720, 198878317568,
  198989456640, 199095543936, 199196579456, 199292563200, 199383495168, 199469375360, 199550203776, 199625980416, 199696705280, 199762378368,
  199822999680, 199878569216, 199929086976, 199974552960, 200014967168, 200050329600, 200080640256, 200105899136, 200126106240, 200141261568,
  200151365120, 200156416896, 200156416896, 200151365120, 200141261568, 200126106240, 200105899136, 200080640256, 200050329600, 200014967168,
  199974552960, 199929086976, 199878569216, 199822999680, 199762378368, 199696705280, 199625980416, 199550203776, 199469375360, 199383495168,
  199292563200, 199196579456, 199095543936, 198989456640, 198878317568, 198762126720, 198640884096, 198514589696, 198383243520, 198246845568,
  198105395840, 197958894336, 197807341056, 197650736000, 197489079168, 197322370560, 197150610176, 196973798016, 196791934080, 196605018368,
  196413050880, 196216031616, 196013960576, 195806837760, 195594663168, 195377436800, 195155158656, 194927828736, 194695447040, 194458013568,
  194215528320, 193967991296, 193715402496, 193457761920, 193195069568, 192927325440, 192654529536, 192376681856, 192093782400, 191805831168,
  191512828160, 191214773376, 190911666816, 190603508480, 190290298368, 189972036480, 189648722816, 189320357376, 188986940160, 188648471168,
  188304950400, 187956377856, 187602753536, 187244077440, 186880349568, 186511569920, 186137738496, 185758855296, 185374920320, 184985933568,
  184591895040, 184192804736, 183788662656, 183379468800, 182965223168, 182545925760, 182121576576, 181692175616, 181257722880, 180818218368,
  180373662080, 179924054016, 179469394176, 179009682560, 178544919168, 178075104000, 177600237056, 177120318336, 176635347840, 176145325568,
  175650251520, 175150125696, 174644948096, 174134718720, 173619437568, 173099104640, 172573719936, 172043283456, 171507795200, 170967255168,
  170421663360, 169871019776, 169315324416, 168754577280, 168188778368, 167617927680, 167042025216, 166461070976, 165875064960, 165284007168,
  164687897600, 164086736256, 163480523136, 162869258240, 162252941568, 161631573120, 161005152896, 160373680896, 159737157120, 159095581568,
  158448954240, 157797275136, 157140544256, 156478761600, 155811927168, 155140040960, 154463102976, 153781113216, 153094071680, 152401978368,
  151704833280, 151002636416, 150295387776, 149583087360, 148865735168, 148143331200, 147415875456, 146683367936, 145945808640, 145203197568,
  144455534720, 143702820096, 142945053696, 142182235520, 141414365568, 140641443840, 139863470336, 139080445056, 138292368000, 137499239168,
  136701058560, 135897826176, 135089542016, 134276206080, 133457818368, 132634378880, 131805887616, 130972344576, 130133749760, 129290103168,
  128441404800, 127587654656, 126728852736, 125864999040, 124996093568, 124122136320, 123243127296, 122359066496, 121469953920, 120575789568,
  119676573440, 118772305536, 117862985856, 116948614400, 116029191168, 115104716160, 114175189376, 113240610816, 112300980480, 111356298368,
  110406564480, 109451778816, 108491941376, 107527052160, 106557111168, 105582118400, 104602073856, 103616977536, 102626829440, 101631629568,
  100631377920, 99626074496, 98615719296, 97600312320, 96579853568, 95554343040, 94523780736, 93488166656, 92447500800, 91401783168,
  90351013760, 89295192576, 88234319616, 87168394880, 86097418368, 85021390080, 83940310016, 82854178176, 81762994560, 80666759168,
  79565472000, 78459133056, 77347742336, 76231299840, 75109805568, 73983259520, 72851661696, 71715012096, 70573310720, 69426557568,
  68274752640, 67117895936, 65955987456, 64789027200, 63617015168, 62439951360, 61257835776, 60070668416, 58878449280, 57681178368,
  56478855680, 55271481216, 54059054976, 52841576960, 51619047168, 50391465600, 49158832256, 47921147136, 46678410240, 45430621568,
  44177781120, 42919888896, 41656944896, 40388949120, 39115901568, 37837802240, 36554651136, 35266448256, 33973193600, 32674887168,
  31371528960, 30063118976, 28749657216, 27431143680, 26107578368, 24778961280, 23445292416, 22106571776, 20762799360, 19413975168,
  18060099200, 16701171456, 15337191936, 13968160640, 12594077568, 11214942720, 9830756096, 8441517696, 7047227520, 5647885568,
  4243491840, 2834046336, 1419549056, 0]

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
[0, 203192408, 405665305, 607418697, 808452591, 1008766994, 1208361912, 1407237352, 1605393322, 1802829829,
  1999546881, 2195544485, 2390822649, 2585381382, 2779220691, 2972340584, 3164741069, 3356422155, 3547383849, 3737626160,
  3927149095, 4115952662, 4304036870, 4491401725, 4678047235, 4863973407, 5049180248, 5233667765, 5417435964, 5600484851,
  5782814431, 5964424709, 6145315689, 6325487375, 6504939770, 6683672877, 6861686697, 7038981231, 7215556480, 7391412442,
  7566549115, 7740966495, 7914664579, 8087643361, 8259902833, 8431442987, 8602263812, 8772365297, 8941747428, 9110410190,
  9278353566, 9445577539, 9612082090, 9777867200, 9942932848, 10107279014, 10270905676, 10433812812, 10596000400, 10757468418,
  10918216843, 11078245653, 11237554826, 11396144339, 11554014170, 11711164298, 11867594702, 12023305361, 12178296255, 12332567364,
  12486118671, 12638950157, 12791061805, 12942453600, 13093125526, 13243077569, 13392309717, 13540821957, 13688614279, 13835686673,
  13982039131, 14127671646, 14272584212, 14416776825, 14560249482, 14703002181, 14845034922, 14986347705, 15126940534, 15266813412,
  15405966345, 15544399340, 15682112406, 15819105553, 15955378793, 16090932139, 16225765606, 16359879209, 16493272967, 16625946898,
  16757901023, 16889135364, 17019649944, 17149444787, 17278519920, 17406875369, 17534511163, 17661427331, 17787623904, 17913100914,
  18037858393, 18161896374, 18285214892, 18407813982, 18529693681, 18650854025, 18771295052, 18891016800, 19010019307, 19128302613,
  19245866756, 19362711777, 19478837715, 19594244610, 19708932502, 19822901431, 19936151437, 20048682559, 20160494836, 20271588306,
  20381963007, 20491618976, 20600556250, 20708774863, 20816274850, 20923056243, 21029119075, 21134463375, 21239089171, 21342996490,
  21446185357, 21548655794, 21650407821, 21751441455, 21851756712, 21951353604, 22050232140, 22148392327, 22245834166, 22342557657,
  22438562795, 22533849571, 22628417971, 22722267978, 22815399569, 22907812717, 22999507388, 23090483543, 23180741138, 23270280122,
  23359100437, 23447202018, 23534584792, 23621248680, 23707193594, 23792419436, 23876926101, 23960713472, 24043781423, 24126129817,
  24207758505, 24288667325, 24368856103, 24448324650, 24527072763, 24605100221, 24682406785, 24758992235, 24834856370, 24909999005,
  24984419971, 25058119116, 25131096303, 25203351416, 25274884350, 25345695014, 25415783332, 25485149242, 25553792695, 25621713656,
  25688912103, 25755388026, 25821141426, 25886172318, 25950480727, 26014066688, 26076930248, 26139071464, 26200490403, 26261187140,
  26321161760, 26380414357, 26438945034, 26496753899, 26553841071, 26610206674, 26665850840, 26720773707, 26774975420, 26828456130,
  26881215992, 26933255167, 26984573821, 27035172124, 27085050250, 27134208378, 27182646689, 27230365372, 27277364630, 27323644665,
  27369205683, 27414047889, 27458171489, 27501576689, 27544263695, 27586232713, 27627483952, 27668017620, 27707833923, 27746933064,
  27785315244, 27822980661, 27859929509, 27896161980, 27931678262, 27966478537, 28000562983, 28033931774, 28066585078, 28098523057,
  28129745867, 28160253658, 28190046576, 28219124760, 28247488342, 28275137444, 28302072179, 28328292651, 28353798956, 28378591178,
  28402669392, 28426033661, 28448684036, 28470620557, 28491843252, 28512352135, 28532147207, 28551228456, 28569595857, 28587249366,
  28604188926, 28620414462, 28635925883, 28650723080, 28664805926, 28678174276, 28690827963, 28702766801, 28713990583, 28724499080,
  28734292041, 28743369190, 28751730226, 28759374825, 28766302634, 28772513273, 28778006335, 28782781381, 28786837944, 28790175523,
  28792793584, 28794691558, 28795868839, 28796324783, 28796058704, 28795069876, 28793357527, 28790920841, 28787758952, 28783870943,
  28779255843, 28773912624, 28767840196, 28761037406, 28753503031, 28745235776, 28736234266, 28726497041, 28716022551, 28704809144,
  28692855059, 28680158415, 28666717195, 28652529229, 28637592173, 28621903472, 28605465250, 28588279674, 28570348792, 28551674490,
  28532258702, 28512103323, 28491210932, 28469582747, 28447220595, 28424126265, 28400301509, 28375748042, 28350467541, 28324461647,
  28297731962, 28270280005, 28242107305, 28213215352, 28183605598, 28153279458, 28122238309, 28090483442, 28058016158, 28024837719,
  27990949349, 27956352234, 27921047471, 27885036168, 27848319395, 27810898181, 27772773516, 27733946351, 27694417596, 27654188122,
  27613258705, 27571630135, 27529303161, 27486278490, 27442556788, 27398138679, 27353025419, 27307218782, 27260719133, 27213526907,
  27165642381, 27117065786, 27067797428, 27017837448, 26967185941, 26915843688, 26863810684, 26811086877, 26757672167, 26703566406,
  26648769396, 26593280889, 26537100719, 26480228534, 26422663932, 26364406456, 26305455735, 26245811202, 26185472235, 26124438300,
  26062708658, 26000282956, 25937160483, 25873340315, 25808821466, 25743602887, 25677683464, 25611062177, 25543737775, 25475708939,
  25406974278, 25337532328, 25267381724, 25196520850, 25124948010, 25052661429, 24979659511, 24905940450, 24831501949, 24756342042,
  24680458574, 24603849120, 24526511475, 24448442986, 24369641294, 24290103486, 24209826834, 24128808409, 24047045146, 23964533879,
  23881271282, 23797253857, 23712477987, 23626939903, 23540635675, 23453561222, 23365712244, 23277084445, 23187673135, 23097473416,
  23006480169, 22914688040, 22822091423, 22728684447, 22634460953, 22539414480, 22443538236, 22346825163, 22249267704, 22150857886,
  22051587280, 21951446958, 21850427440, 21748518637, 21645709780, 21541989372, 21437344995, 21331763243, 21225229565, 21117728064,
  21009241254, 20899749694, 20789231540, 20677661882, 20565011022, 20451884513, 20338290279, 20224214940, 20109639511, 19994571934,
  19879009329, 19763042390, 19646496818, 19529452898, 19411907619, 19293857927, 19175300728, 19056232883, 18936651211, 18816552485,
  18695927531, 18574778935, 18453103330, 18330897298, 18208157373, 18084880034, 17961055520, 17836686403, 17711769001, 17586299589,
  17460274359, 17333682989, 17206528038, 17078805542, 16950511445, 16821641639, 16692191949, 16562158131, 16431535870, 16300313851,
  16168494547, 16036073420, 15903045852, 15769407142, 15635152509, 15500364859, 15365112570, 15229214303, 15092679671, 14955488395,
  14817634975, 14679129198, 14539949976, 14400091515, 14259642933, 14118503036, 13976665644, 13834124481, 13690873110, 13546904975,
  13402213398, 13256808677, 13110666650, 12963780195, 12816141996, 12667762607, 12518616349, 12368695431, 12218010562, 12066534804,
  11914317350, 11761311341, 11607488521, 11452839885, 11297356156, 11141027837, 10983866038, 10825839847, 10666938984, 10507152907,
  10346470737, 10184903784, 10022418035, 9859001634, 9694642392, 9529362051, 9363131460, 9195885237, 9027663931, 8858441068,
  8688179534, 8516905189, 8344557872, 8171173007, 7996676198, 7821088647, 7644381562, 7466534120, 7287530412, 7107346164,
  6925955898, 6743340718, 6559476989, 6374340212, 6187906661, 6000144027, 5811048272, 5620564066, 5428659580, 5235301256,
  5040453360, 4844077697, 4646134488, 4446580177, 4245369339, 4042452635, 3837788618, 3631305426, 3422941259, 3212629089,
  3000295395, 2785859487, 2569232939, 2350317191, 2129006681, 1905170315, 1678667129, 1449335019, 1216984401, 981392753,
  742288415, 499339608, 252125867, 0]

private def eVec130 : List Nat :=
[0, 7959102, 15895961, 23810378, 31702157, 39571102, 47417018, 55239711, 63038991, 70814665,
  78566546, 86294444, 93998174, 101677549, 109332385, 116962500, 124567712, 132147841, 139702708, 147232135,
  154735946, 162213966, 169666021, 177091940, 184491550, 191864683, 199211169, 206530843, 213823537, 221089088,
  228327332, 235538108, 242721255, 249876614, 257004026, 264103336, 271174389, 278217030, 285231106, 292216467,
  299172962, 306100443, 312998762, 319867773, 326707332, 333517296, 340297521, 347047868, 353768196, 360458368,
  367118247, 373747697, 380346584, 386914775, 393452139, 399958546, 406433867, 412877975, 419290744, 425672049,
  432021768, 438339777, 444625958, 450880191, 457102358, 463292344, 469450033, 475575313, 481668071, 487728197,
  493755582, 499750118, 505711699, 511640221, 517535579, 523397673, 529226401, 535021664, 540783366, 546511409,
  552205699, 557866142, 563492647, 569085123, 574643481, 580167633, 585657493, 591112977, 596534000, 601920481,
  607272340, 612589497, 617871874, 623119395, 628331985, 633509571, 638652080, 643759442, 648831588, 653868448,
  658869958, 663836051, 668766664, 673661734, 678521200, 683345002, 688133083, 692885384, 697601851, 702282429,
  706927065, 711535708, 716108306, 720644812, 725145176, 729609354, 734037300, 738428970, 742784321, 747103313,
  751385906, 755632061, 759841741, 764014909, 768151531, 772251573, 776315003, 780341791, 784331905, 788285318,
  792202002, 796081931, 799925081, 803731427, 807500946, 811233618, 814929423, 818588341, 822210354, 825795447,
  829343603, 832854808, 836329049, 839766314, 843166592, 846529874, 849856149, 853145412, 856397655, 859612873,
  862791062, 865932218, 869036340, 872103426, 875133477, 878126492, 881082476, 884001429, 886883357, 889728265,
  892536159, 895307046, 898040934, 900737832, 903397752, 906020702, 908606697, 911155748, 913667870, 916143077,
  918581386, 920982814, 923347378, 925675096, 927965989, 930220076, 932437380, 934617923, 936761730, 938868829,
  940939247, 942973015, 944970165, 946930731, 948854748, 950742252, 952593284, 954407882, 956186088, 957927946,
  959633500, 961302796, 962935882, 964532806, 966093620, 967618375, 969107124, 970559921, 971976822, 973357883,
  974703165, 976012724, 977286623, 978524923, 979727687, 980894979, 982026864, 983123409, 984184681, 985210748,
  986201681, 987157549, 988078423, 988964377, 989815484, 990631819, 991413455, 992160470, 992872941, 993550946,
  994194563, 994803871, 995378953, 995919887, 996426757, 996899646, 997338636, 997743812, 998115259, 998453063,
  998757309, 999028085, 999265478, 999469576, 999640469, 999778246, 999882997, 999954811, 999993782, 1000000000,
  999973558, 999914547, 999823063, 999699198, 999543046, 999354703, 999134264, 998881823, 998597478, 998281324,
  997933459, 997553979, 997142983, 996700568, 996226833, 995721876, 995185797, 994618694, 994020668, 993391818,
  992732245, 992042049, 991321332, 990570193, 989788735, 988977059, 988135266, 987263460, 986361741, 985430214,
  984468979, 983478140, 982457800, 981408063, 980329031, 979220807, 978083497, 976917202, 975722028, 974498078,
  973245456, 971964266, 970654614, 969316602, 967950336, 966555920, 965133458, 963683056, 962204818, 960698849,
  959165253, 957604135, 956015601, 954399755, 952756701, 951086545, 949389392, 947665346, 945914512, 944136996,
  942332901, 940502333, 938645395, 936762194, 934852833, 932917418, 930956148, 928969222, 926956838, 924919191,
  922856477, 920768887, 918656613, 916519845, 914358771, 912173579, 909964453, 907731579, 905475138, 903195312,
  900892281, 898566223, 896217316, 893845734, 891451654, 889035247, 886596685, 884136140, 881653779, 879149771,
  876624282, 874077478, 871509522, 868920578, 866310806, 863680367, 861029420, 858358122, 855666631, 852955100,
  850223686, 847472540, 844701814, 841911660, 839102226, 836273660, 833426110, 830559723, 827674642, 824771011,
  821848974, 818908672, 815950245, 812973833, 809979574, 806967606, 803938064, 800891084, 797826800, 794745346,
  791646852, 788531451, 785399271, 782250444, 779085095, 775903354, 772705344, 769491193, 766261023, 763014959,
  759753122, 756475634, 753182614, 749874184, 746550460, 743211562, 739857605, 736488705, 733104977, 729706536,
  726293495, 722865965, 719424058, 715967886, 712497557, 709013180, 705514864, 702002716, 698476842, 694937348,
  691384339, 687817917, 684238188, 680645253, 677039213, 673420170, 669788223, 666143472, 662486015, 658815950,
  655133374, 651438384, 647731073, 644011539, 640279874, 636536171, 632780524, 629013025, 625233763, 621442831,
  617640317, 613826311, 610000902, 606164176, 602316221, 598457124, 594586969, 590705843, 586813829, 582911011,
  578997473, 575073296, 571138564, 567193356, 563237753, 559271836, 555295683, 551309374, 547312987, 543306599,
  539290287, 535264127, 531228195, 527182567, 523127317, 519072067, 515016817, 510961567, 506906317, 502851067,
  498795817, 494740567, 490685317, 486630067, 482574817, 478519567, 474464317, 470409067, 466353817, 462298567,
  458243317, 454188067, 450132817, 446077567, 442022317, 437967067, 433911817, 429856567, 425801317, 421746067,
  417690817, 413635567, 409580317, 405525067, 401469817, 397414567, 393359317, 389304067, 385248817, 381193567,
  377138317, 373083067, 369027817, 364972567, 360917317, 356862067, 352806817, 348751567, 344696317, 340641067,
  336585817, 332530567, 328475317, 324420067, 320364817, 316309567, 312254317, 308199067, 304143817, 300088567,
  296033317, 291978067, 287922817, 283867567, 279812317, 275757067, 271701817, 267646566, 263591315, 259536064,
  255480813, 251425562, 247370311, 243315060, 239259809, 235204558, 231149307, 227094056, 223038805, 218983554,
  214928303, 210873052, 206817801, 202762550, 198707299, 194652048, 190596797, 186541546, 182486295, 178431044,
  174375793, 170320542, 166265291, 162210040, 158154789, 154099538, 150044287, 145989036, 141933785, 137878534,
  133823283, 129768032, 125712781, 121657530, 117602279, 113547028, 109491777, 105436526, 101381275, 97326024,
  93270773, 89215522, 85160271, 81105020, 77049769, 72994518, 68939267, 64884016, 60828765, 56773514,
  52718263, 48663012, 44607761, 40552510, 36497259, 32442008, 28386757, 24331506, 20276255, 16221004,
  12165753, 8110502, 4055251, 0]

private def u130 : List Nat :=
[0, 203192409, 405665306, 607418698, 808452592, 1008766995, 1208361913, 1407237353, 1605393323, 1802829830,
  1999546882, 2195544486, 2390822650, 2585381383, 2779220692, 2972340585, 3164741070, 3356422156, 3547383850, 3737626161,
  3927149096, 4115952663, 4304036871, 4491401726, 4678047236, 4863973408, 5049180249, 5233667766, 5417435965, 5600484852,
  5782814432, 5964424710, 6145315690, 6325487376, 6504939771, 6683672878, 6861686698, 7038981232, 7215556481, 7391412443,
  7566549116, 7740966496, 7914664580, 8087643362, 8259902834, 8431442988, 8602263813, 8772365298, 8941747429, 9110410191,
  9278353567, 9445577540, 9612082091, 9777867201, 9942932849, 10107279015, 10270905677, 10433812813, 10596000401, 10757468419,
  10918216844, 11078245654, 11237554827, 11396144340, 11554014171, 11711164299, 11867594703, 12023305362, 12178296256, 12332567365,
  12486118672, 12638950158, 12791061806, 12942453601, 13093125527, 13243077570, 13392309718, 13540821958, 13688614280, 13835686674,
  13982039132, 14127671647, 14272584213, 14416776826, 14560249483, 14703002182, 14845034923, 14986347706, 15126940535, 15266813413,
  15405966346, 15544399341, 15682112407, 15819105554, 15955378794, 16090932140, 16225765607, 16359879210, 16493272968, 16625946899,
  16757901024, 16889135365, 17019649945, 17149444788, 17278519921, 17406875370, 17534511164, 17661427332, 17787623905, 17913100915,
  18037858394, 18161896375, 18285214893, 18407813983, 18529693682, 18650854026, 18771295053, 18891016801, 19010019308, 19128302614,
  19245866757, 19362711778, 19478837716, 19594244611, 19708932503, 19822901432, 19936151438, 20048682560, 20160494837, 20271588307,
  20381963008, 20491618977, 20600556251, 20708774864, 20816274851, 20923056244, 21029119076, 21134463376, 21239089172, 21342996491,
  21446185358, 21548655795, 21650407822, 21751441456, 21851756713, 21951353605, 22050232141, 22148392328, 22245834167, 22342557658,
  22438562796, 22533849572, 22628417972, 22722267979, 22815399570, 22907812718, 22999507389, 23090483544, 23180741139, 23270280123,
  23359100438, 23447202019, 23534584793, 23621248681, 23707193595, 23792419437, 23876926102, 23960713473, 24043781424, 24126129818,
  24207758506, 24288667326, 24368856104, 24448324651, 24527072764, 24605100222, 24682406786, 24758992236, 24834856371, 24909999006,
  24984419972, 25058119117, 25131096304, 25203351417, 25274884351, 25345695015, 25415783333, 25485149243, 25553792696, 25621713657,
  25688912104, 25755388027, 25821141427, 25886172319, 25950480728, 26014066689, 26076930249, 26139071465, 26200490404, 26261187141,
  26321161761, 26380414358, 26438945035, 26496753900, 26553841072, 26610206675, 26665850841, 26720773708, 26774975421, 26828456131,
  26881215993, 26933255168, 26984573822, 27035172125, 27085050251, 27134208379, 27182646690, 27230365373, 27277364631, 27323644666,
  27369205684, 27414047890, 27458171490, 27501576690, 27544263696, 27586232714, 27627483953, 27668017621, 27707833924, 27746933065,
  27785315245, 27822980662, 27859929510, 27896161981, 27931678263, 27966478538, 28000562984, 28033931775, 28066585079, 28098523058,
  28129745868, 28160253659, 28190046577, 28219124761, 28247488343, 28275137445, 28302072180, 28328292652, 28353798957, 28378591179,
  28402669393, 28426033662, 28448684037, 28470620558, 28491843253, 28512352136, 28532147208, 28551228457, 28569595858, 28587249367,
  28604188927, 28620414463, 28635925884, 28650723081, 28664805927, 28678174277, 28690827964, 28702766802, 28713990584, 28724499081,
  28734292042, 28743369191, 28751730227, 28759374826, 28766302635, 28772513274, 28778006336, 28782781382, 28786837945, 28790175524,
  28792793585, 28794691559, 28795868840, 28796324784, 28796058705, 28795069877, 28793357528, 28790920842, 28787758953, 28783870944,
  28779255844, 28773912625, 28767840197, 28761037407, 28753503032, 28745235777, 28736234267, 28726497042, 28716022552, 28704809145,
  28692855060, 28680158416, 28666717196, 28652529230, 28637592174, 28621903473, 28605465251, 28588279675, 28570348793, 28551674491,
  28532258703, 28512103324, 28491210933, 28469582748, 28447220596, 28424126266, 28400301510, 28375748043, 28350467542, 28324461648,
  28297731963, 28270280006, 28242107306, 28213215353, 28183605599, 28153279459, 28122238310, 28090483443, 28058016159, 28024837720,
  27990949350, 27956352235, 27921047472, 27885036169, 27848319396, 27810898182, 27772773517, 27733946352, 27694417597, 27654188123,
  27613258706, 27571630136, 27529303162, 27486278491, 27442556789, 27398138680, 27353025420, 27307218783, 27260719134, 27213526908,
  27165642382, 27117065787, 27067797429, 27017837449, 26967185942, 26915843689, 26863810685, 26811086878, 26757672168, 26703566407,
  26648769397, 26593280890, 26537100720, 26480228535, 26422663933, 26364406457, 26305455736, 26245811203, 26185472236, 26124438301,
  26062708659, 26000282957, 25937160484, 25873340316, 25808821467, 25743602888, 25677683465, 25611062178, 25543737776, 25475708940,
  25406974279, 25337532329, 25267381725, 25196520851, 25124948011, 25052661430, 24979659512, 24905940451, 24831501950, 24756342043,
  24680458575, 24603849121, 24526511476, 24448442987, 24369641295, 24290103487, 24209826835, 24128808410, 24047045147, 23964533880,
  23881271283, 23797253858, 23712477988, 23626939904, 23540635676, 23453561223, 23365712245, 23277084446, 23187673136, 23097473417,
  23006480170, 22914688041, 22822091424, 22728684448, 22634460954, 22539414481, 22443538237, 22346825164, 22249267705, 22150857887,
  22051587281, 21951446959, 21850427441, 21748518638, 21645709781, 21541989373, 21437344996, 21331763244, 21225229566, 21117728065,
  21009241255, 20899749695, 20789231541, 20677661883, 20565011023, 20451884514, 20338290280, 20224214941, 20109639512, 19994571935,
  19879009330, 19763042391, 19646496819, 19529452899, 19411907620, 19293857928, 19175300729, 19056232884, 18936651212, 18816552486,
  18695927532, 18574778936, 18453103331, 18330897299, 18208157374, 18084880035, 17961055521, 17836686404, 17711769002, 17586299590,
  17460274360, 17333682990, 17206528039, 17078805543, 16950511446, 16821641640, 16692191950, 16562158132, 16431535871, 16300313852,
  16168494548, 16036073421, 15903045853, 15769407143, 15635152510, 15500364860, 15365112571, 15229214304, 15092679672, 14955488396,
  14817634976, 14679129199, 14539949977, 14400091516, 14259642934, 14118503037, 13976665645, 13834124482, 13690873111, 13546904976,
  13402213399, 13256808678, 13110666651, 12963780196, 12816141997, 12667762608, 12518616350, 12368695432, 12218010563, 12066534805,
  11914317351, 11761311342, 11607488522, 11452839886, 11297356157, 11141027838, 10983866039, 10825839848, 10666938985, 10507152908,
  10346470738, 10184903785, 10022418036, 9859001635, 9694642393, 9529362052, 9363131461, 9195885238, 9027663932, 8858441069,
  8688179535, 8516905190, 8344557873, 8171173008, 7996676199, 7821088648, 7644381563, 7466534121, 7287530413, 7107346165,
  6925955899, 6743340719, 6559476990, 6374340213, 6187906662, 6000144028, 5811048273, 5620564067, 5428659581, 5235301257,
  5040453361, 4844077698, 4646134489, 4446580178, 4245369340, 4042452636, 3837788619, 3631305427, 3422941260, 3212629090,
  3000295396, 2785859488, 2569232940, 2350317192, 2129006682, 1905170316, 1678667130, 1449335020, 1216984402, 981392754,
  742288416, 499339609, 252125868, 0]

private def c170_out : List Nat :=
[0, 171096750, 341590464, 511481124, 680768714, 849453215, 1017534608, 1185012875, 1351887996, 1518159951,
  1683828720, 1848894281, 2013356612, 2177215689, 2340471489, 2503123986, 2665173154, 2826618966, 2987461393, 3147700405,
  3307335971, 3466368058, 3624796631, 3782621655, 3939843091, 4096460900, 4252475041, 4407885469, 4562692139, 4716895002,
  4870494008, 5023489104, 5175880234, 5327667339, 5478850358, 5629429227, 5779403878, 5928774240, 6077540239, 6225701797,
  6373258831, 6520211256, 6666558982, 6812301914, 6957439952, 7101972993, 7245900927, 7389223640, 7531941012, 7674052916,
  7815559220, 7956459785, 8096754464, 8236443104, 8375525543, 8514001610, 8651871125, 8789133918, 8925789828, 9061838706,
  9197280416, 9332114829, 9466341825, 9599961294, 9732973133, 9865377248, 9997173553, 10128361970, 10258942428, 10388914863,
  10518279221, 10647035453, 10775183517, 10902723380, 11029655014, 11155978397, 11281693516, 11406800362, 11531298934, 11655189235,
  11778471275, 11901145070, 12023210642, 12144668019, 12265517235, 12385758327, 12505391339, 12624416318, 12742833317, 12860642394,
  12977843609, 13094437029, 13210422723, 13325800766, 13440571235, 13554734212, 13668289781, 13781238032, 13893579057, 14005312951,
  14116439813, 14226959745, 14336872849, 14446179236, 14554879015, 14662972297, 14770459196, 14877339829, 14983614314, 15089282771,
  15194345322, 15298802090, 15402653200, 15505898779, 15608538953, 15710573852, 15812003604, 15912828340, 16013048191, 16112663288,
  16211673763, 16310079747, 16407881373, 16505078772, 16601672076, 16697661416, 16793046924, 16887828729, 16982006961, 17075581749,
  17168553221, 17260921503, 17352686720, 17443848996, 17534408453, 17624365211, 17713719388, 17802471104, 17890620482, 17978167641,
  18065112699, 18151455770, 18237196964, 18322336388, 18406874146, 18490810338, 18574145063, 18656878416, 18739010486, 18820541360,
  18901471118, 18981799836, 19061527584, 19140654429, 19219180430, 19297105643, 19374430117, 19451153895, 19527277013, 19602799503,
  19677721389, 19752042689, 19825763416, 19898883575, 19971403165, 20043322176, 20114640591, 20185358384, 20255475522, 20324991962,
  20393907653, 20462222534, 20529936535, 20597049577, 20663561571, 20729472417, 20794782005, 20859490215, 20923596916, 20987101965,
  21050005206, 21112306473, 21174005585, 21235102350, 21295596562, 21355488002, 21414776435, 21473461614, 21531543275, 21589021140,
  21645894913, 21702164284, 21757828924, 21812888487, 21867342609, 21921190907, 21974432978, 22027068399, 22079096727, 22130517496,
  22181330219, 22231534385, 22281129457, 22330114874, 22378490048, 22426254362, 22473407172, 22519947802, 22565875546, 22611189663,
  22655889378, 22699973877, 22743442309, 22786293780, 22828527353, 22870142043, 22911136815, 22951510581, 22991262194, 23030390443,
  23068894050, 23106771661, 23144021836, 23180643041, 23216633633, 23251991839, 23286719096, 23320816825, 23354286790, 23387130904,
  23419350514, 23450946949, 23481921493, 23512275437, 23542010055, 23571126601, 23599626311, 23627510376, 23654779995, 23681436348,
  23707480597, 23732913885, 23757737310, 23781951924, 23805558815, 23828559106, 23850953792, 23872743823, 23893930239, 23914514034,
  23934496212, 23953877898, 23972659999, 23990843376, 24008428899, 24025417477, 24041809941, 24057607104, 24072809759, 24087418680,
  24101434621, 24114858347, 24127690604, 24139932087, 24151583472, 24162645446, 24173118677, 24183003874, 24192301664, 24201012559,
  24209137114, 24216675865, 24223629877, 24229999183, 24235784290, 24240985682, 24245603824, 24249639160, 24253092112, 24255963081,
  24258252446, 24259960531, 24261087673, 24261634187, 24261600366, 24260986481, 24259792780, 24258019453, 24255666704, 24252734714,
  24249223640, 24245133617, 24240464717, 24235217028, 24229390614, 24222985514, 24216001743, 24208439292, 24200298125, 24191578183,
  24182279340, 24172401485, 24161944481, 24150908165, 24139292346, 24127096808, 24114321823, 24100968063, 24087035129, 24072522683,
  24057430268, 24041757397, 24025503644, 24008668462, 23991251272, 23973252024, 23954670072, 23935504737, 23915755307, 23895421038,
  23874501150, 23852994829, 23830901326, 23808219754, 23784949190, 23761088674, 23736637312, 23711594064, 23685957852, 23659727666,
  23632902344, 23605481020, 23577462558, 23548845661, 23519628987, 23489811148, 23459390708, 23428366304, 23396736400, 23364499408,
  23331653687, 23298197542, 23264129355, 23229447316, 23194149557, 23158234149, 23121699301, 23084543062, 23046763108, 23008357366,
  22969323621, 22929659451, 22889362600, 22848430473, 22806860697, 22764650476, 22721797155, 22678297925, 22634149870, 22589349998,
  22543895192, 22497782202, 22451007688, 22403568188, 22355460117, 22306679772, 22257223280, 22207086768, 22156266059, 22104756814,
  22052554520, 21999654482, 21946051806, 21891741393, 21836717917, 21780975816, 21724509269, 21667312245, 21609378325, 21550700764,
  21491272460, 21431085920, 21370133218, 21308405955, 21245895197, 21182591442, 21118484468, 21053563281, 20987815994, 20921229668,
  20853790123, 20785481652, 20716286667, 20646185169, 20575153090, 20503733211, 20431923790, 20359784667, 20287343088, 20214504632,
  20141267496, 20067625591, 19993581342, 19919132890, 19844278355, 19769015836, 19693339026, 19617250376, 19540747926, 19463829693,
  19386493676, 19308733330, 19230542024, 19151926802, 19072894789, 18993425375, 18913511701, 18833170315, 18752394324, 18671186268,
  18589567837, 18507503255, 18424985378, 18342016697, 18258604641, 18174737004, 18090411356, 18005625228, 17920376143, 17834661582,
  17748484098, 17661841143, 17574724963, 17487132902, 17399067548, 17310526212, 17221516814, 17132025973, 17042034701, 16951550938,
  16860571800, 16769187979, 16677225172, 16584763662, 16491800435, 16398332434, 16304356562, 16209869677, 16114868594, 16019350083,
  15923304967, 15826735829, 15729639298, 15632011953, 15533850324, 15435150887, 15335903877, 15236111862, 15135771157, 15034878033,
  14933428678, 14831412765, 14728832850, 14625684964, 14521965048, 14417668989, 14312792607, 14207331655, 14101281811, 13994631757,
  13887383961, 13779533880, 13671076890, 13562008286, 13452323282, 13342104778, 13231421146, 13120091043, 13008124075, 12895499958,
  12782213185, 12668273537, 12553659920, 12438366534, 12322482489, 12205906585, 12088632636, 11970654357, 11851965305, 11732558915,
  11612428503, 11491584358, 11370002310, 11247675229, 11124595790, 11000774539, 10876185786, 10750821732, 10624693076, 10497772870,
  10370110296, 10241658485, 10112389170, 9982293335, 9851361690, 9719584726, 9586973541, 9453497211, 9319145441, 9183907676,
  9047773022, 8910752775, 8772812905, 8633941540, 8494126475, 8353389434, 8211701248, 8068996516, 7925315766, 7780632504,
  7634909595, 7488172874, 7340362158, 7191512846, 7041550516, 6890496342, 6738321503, 6585005146, 6430531329, 6274875744,
  6118012878, 5959923795, 5800584820, 5639971410, 5478059794, 5314817613, 5150240777, 4984273898, 4816885086, 4648040717,
  4477704985, 4305839618, 4132404751, 3957356736, 3780650045, 3602235226, 3422070707, 3240084485, 3056214602, 2870393851,
  2682548506, 2492597641, 2300452555, 2106014362, 1909177110, 1709809227, 1507769152, 1302894014, 1094993205, 883842771,
  669168904, 450636243, 227817160, 0]

private def c171_out : List Nat :=
[0, 169582719, 338568316, 506956790, 674748138, 841942358, 1008539445, 1174539396, 1339942205, 1504747865,
  1668956370, 1832567711, 1995581878, 2157998861, 2319818649, 2481041228, 2641666583, 2801694698, 2961125556, 3119959137,
  3278195420, 3435834382, 3592875999, 3749320243, 3905167085, 4060416495, 4215068438, 4369122879, 4522579779, 4675439097,
  4827700789, 4979364808, 5130431104, 5280899624, 5430770311, 5580043106, 5728717945, 5876794761, 6024273482, 6171154033,
  6317436334, 6463120301, 6608205845, 6752692872, 6896581282, 7039870971, 7182561828, 7324653736, 7466146573, 7607040209,
  7747334506, 7887029320, 8026124499, 8164619880, 8302515293, 8439810577, 8576505579, 8712600157, 8848094182, 8982987532,
  9117280095, 9250971765, 9384062446, 9516552049, 9648440493, 9779727704, 9910413615, 10040498167, 10169981308, 10298862993,
  10427143184, 10554821849, 10681898962, 10808374504, 10934248462, 11059520829, 11184191604, 11308260791, 11431728401, 11554594449,
  11676858957, 11798521953, 11919583468, 12040043539, 12159902208, 12279159522, 12397815530, 12515870288, 12633323855, 12750176293,
  12866427669, 12982078054, 13097127523, 13211576152, 13325424023, 13438671221, 13551317833, 13663363951, 13774809668, 13885655080,
  13995900285, 14105545388, 14214590491, 14323035701, 14430881126, 14538126875, 14644773061, 14750819796, 14856267196, 14961115377,
  15065364457, 15169014555, 15272065791, 15374518286, 15476372161, 15577627538, 15678284540, 15778343290, 15877803912, 15976666529,
  16074931264, 16172598240, 16269667580, 16366139406, 16462013840, 16557291003, 16651971015, 16746053996, 16839540064, 16932429335,
  17024721925, 17116417947, 17207517514, 17298020735, 17387927719, 17477238575, 17565953416, 17654072350, 17741595485, 17828522923,
  17914854765, 18000591107, 18085732042, 18170277659, 18254228046, 18337583286, 18420343459, 18502508639, 18584078896, 18665054295,
  18745434895, 18825220751, 18904411913, 18983008424, 19061010321, 19138417637, 19215230397, 19291448621, 19367072322, 19442101507,
  19516536176, 19590376325, 19663621941, 19736273002, 19808329481, 19879791340, 19950658534, 20020931010, 20090608706, 20159691550,
  20228179461, 20296072349, 20363370113, 20430072643, 20496179818, 20561691507, 20626607568, 20690927847, 20754652179, 20817780386,
  20880312277, 20942247650, 21003586288, 21064327962, 21124472428, 21184019428, 21242968689, 21301319922, 21359072822, 21416227070,
  21472782327, 21528738238, 21584094430, 21638850510, 21693006068, 21746560671, 21799513868, 21851865186, 21903614129, 21954760177,
  22005302787, 22055241390, 22104575391, 22153304167, 22201427066, 22248943407, 22295852477, 22342153530, 22387845784, 22432928422,
  22477400588, 22521261383, 22564509866, 22607145049, 22649165895, 22690571313, 22731360154, 22771531207, 22811083193, 22850014758,
  22888324464, 22926010779, 22963072064, 22999506549, 23035315643, 23070500734, 23105063194, 23139004736, 23172327222, 23205031952,
  23237120207, 23268593224, 23299452249, 23329698509, 23359333212, 23388357549, 23416772666, 23444579718, 23471779840, 23498374151,
  23524363750, 23549749692, 23574532987, 23598714680, 23622295852, 23645277456, 23667660401, 23689445687, 23710634267, 23731227104,
  23751225282, 23770629670, 23789441089, 23807660370, 23825288384, 23842325924, 23858773764, 23874632661, 23889903351, 23904586551,
  23918682990, 23932193378, 23945118374, 23957458619, 23969214764, 23980387442, 23990977328, 24000985014, 24010410979, 24019255744,
  24027519811, 24035204210, 24042308945, 24048834489, 24054781295, 24060149795, 24064940402, 24069153506, 24072789478, 24075848667,
  24078331367, 24080237884, 24081568503, 24082323489, 24082503083, 24082107504, 24081136915, 24079591490, 24077471383, 24074776724,
  24071507620, 24067664117, 24063246276, 24058254134, 24052687704, 24046546975, 24039831913, 24032542457, 24024678523, 24016239960,
  24007226633, 23997638381, 23987475017, 23976736328, 23965422073, 23953532498, 23941068248, 23928028903, 23914414101, 23900223365,
  23885456188, 23870112123, 23854190602, 23837691027, 23820613324, 23802956828, 23784720841, 23765904634, 23746507443, 23726528470,
  23705966884, 23684821918, 23663092669, 23640778196, 23617877522, 23594389737, 23570313786, 23545648575, 23520393078, 23494546118,
  23468106813, 23441074011, 23413446403, 23385222633, 23356401300, 23326980955, 23296960223, 23266337555, 23235111352, 23203279962,
  23170841679, 23137794873, 23104137725, 23069868357, 23034984831, 22999485346, 22963367942, 22926630288, 22889270304, 22851285766,
  22812674247, 22773433485, 22733560878, 22693054048, 22651910196, 22610126661, 22567700630, 22524629186, 22480909334, 22436537954,
  22391511797, 22345827521, 22299481666, 22252470647, 22204790763, 22156438143, 22107408917, 22057698913, 22007303797, 21956219063,
  21904440022, 21851961790, 21798779277, 21744887168, 21690279913, 21634951705, 21578896528, 21522107979, 21464579333, 21406303508,
  21347273034, 21287480012, 21226916069, 21165572303, 21103439245, 21040506712, 20976763753, 20912198527, 20846798149, 20780548499,
  20713433939, 20645436961, 20576537658, 20506712079, 20436500430, 20365900980, 20294911989, 20223593296, 20151972147, 20079954121,
  20007537415, 19934715940, 19861492121, 19787864099, 19713829994, 19639387905, 19564531525, 19489263305, 19413581284, 19337483481,
  19260967894, 19184027977, 19106657101, 19028862309, 18950650726, 18872001742, 18792908498, 18713387542, 18633431981, 18553044355,
  18472246354, 18391002202, 18309304754, 18227156503, 18144564876, 18061517669, 17978012451, 17894046753, 17809618098, 17724723966,
  17639366912, 17553544387, 17467248637, 17380477006, 17293232082, 17205511176, 17117322208, 17028651797, 16939480955, 16849817622,
  16759658914, 16669095523, 16577953146, 16486312066, 16394169269, 16301521698, 16208366256, 16114699801, 16020519148, 15925821067,
  15830596381, 15734847673, 15638571572, 15541764657, 15444423458, 15346544451, 15248117871, 15149146286, 15049626011, 14949553317,
  14848924392, 14747728909, 14645969424, 14543641968, 14440742482, 14337266853, 14233210901, 14128570378, 14023340964, 13917511340,
  13811083974, 13704054323, 13596417763, 13488169589, 13379305015, 13269906941, 13160043739, 13049534066, 12938387528, 12826583841,
  12714117498, 12600998280, 12487205093, 12372732137, 12257668522, 12141913048, 12025459529, 11908301680, 11790433057, 11671847097,
  11552537115, 11432513400, 11311751782, 11190245131, 11067986122, 10944985301, 10821216978, 10696673354, 10571365128, 10445265352,
  10318423208, 10190791827, 10062342942, 9933067537, 9802956322, 9671999788, 9540209033, 9407553133, 9274021793, 9139604458,
  9004290234, 8868090417, 8730970977, 8592920042, 8453925407, 8314008796, 8173141040, 8031256738, 7888396418, 7744533586,
  7599631107, 7453714816, 7306724530, 7158695648, 7009553748, 6859320004, 6707965595, 6555469668, 6401816281, 6246981126,
  6090938689, 5933670036, 5775151491, 5615358511, 5454267325, 5291845574, 5128089168, 4962942719, 4796374337, 4628350398,
  4458835096, 4287790159, 4115175722, 3940948137, 3765061876, 3587467487, 3408123398, 3226957606, 3043908153, 2858907832,
  2671882917, 2482752482, 2291427826, 2097810063, 1901793241, 1703245788, 1502026143, 1297971435, 1090891056, 880561052,
  666707614, 448995383, 226996730, 0]

private def c172_m0 : List Nat :=
[0, 167820200, 335049530, 501688005, 667735640, 833192449, 998058444, 1162333636, 1326018035, 1489111650,
  1651614488, 1813526554, 1974847853, 2135578387, 2295718157, 2455267162, 2614225398, 2772592861, 2930369544, 3087555437,
  3244150529, 3400154806, 3555568251, 3710390846, 3864622569, 4018263395, 4171313297, 4323772245, 4475640205, 4626917141,
  4777603012, 4927697774, 5077201380, 5226113778, 5374434913, 5522164725, 5669303149, 5815850117, 5961805555, 6107169384,
  6251941520, 6396121874, 6539710350, 6682706846, 6825111254, 6966923460, 7108143341, 7248770767, 7388805601, 7528247696,
  7667096896, 7805353054, 7943016032, 8080085700, 8216561936, 8352444629, 8487733679, 8622428994, 8756530489, 8890038087,
  9022951719, 9155271321, 9286996838, 9418128222, 9548665431, 9678608429, 9807957188, 9936711685, 10064871904, 10192437834,
  10319409471, 10445786817, 10571569878, 10696758667, 10821353201, 10945353503, 11068759601, 11191571528, 11313789322, 11435413028,
  11556442692, 11676878367, 11796720109, 11915967979, 12034622041, 12152682364, 12270149019, 12387022081, 12503301629, 12618987745,
  12734080515, 12848580027, 12962486372, 13075799645, 13188519942, 13300647364, 13412182013, 13523123993, 13633473411, 13743230378,
  13852395004, 13960967402, 14068947686, 14176335971, 14283132375, 14389337017, 14494950017, 14599971496, 14704401576, 14808240379,
  14911488029, 15014144650, 15116210366, 15217685302, 15318569584, 15418863336, 15518566683, 15617679750, 15716202662, 15814135542,
  15911478514, 16008231700, 16104395222, 16199969201, 16294953756, 16389349007, 16483155070, 16576372061, 16669000093, 16761039279,
  16852489728, 16943351549, 17033624848, 17123309731, 17212406308, 17300914685, 17388834965, 17476167248, 17562911630, 17649068204,
  17734637058, 17819618278, 17904011947, 17987818144, 18071036943, 18153668415, 18235712623, 18317169628, 18398039483, 18478322238,
  18558017936, 18637126616, 18715648308, 18793583040, 18870930830, 18947691692, 19023865633, 19099452653, 19174452747, 19248865902,
  19322692099, 19395931310, 19468583500, 19540648625, 19612126632, 19683017462, 19753321044, 19823037300, 19892166141, 19960707469,
  20028661177, 20096027147, 20162805250, 20228995348, 20294597291, 20359610918, 20424036055, 20487872518, 20551120108, 20613778615,
  20675847814, 20737327469, 20798217328, 20858517125, 20918226579, 20977345395, 21035873260, 21093809847, 21151154810, 21207907787,
  21264068397, 21319636241, 21374610900, 21428991935, 21482778889, 21535971281, 21588568608, 21640570345, 21691975942, 21742784823,
  21792996387, 21842610006, 21891625022, 21940040748, 21987856466, 22035071425, 22081684839, 22127695886, 22173103705, 22217907395,
  22262106010, 22305698560, 22348684005, 22391061252, 22432829150, 22473986488, 22514531985, 22554464288, 22593781961, 22632483473,
  22670567189, 22708031344, 22744877305, 22781106422, 22816720026, 22851719431, 22886106291, 22919882409, 22953049029, 22985607376,
  23017558633, 23048903990, 23079644621, 23109781680, 23139316304, 23168249587, 23196582631, 23224316520, 23251452320, 23277991080,
  23303933803, 23329281449, 23354035014, 23378195528, 23401763896, 23424740977, 23447127723, 23468925039, 23490133841, 23510755163,
  23530789828, 23550238611, 23569102297, 23587381710, 23605077598, 23622190692, 23638721702, 23654671321, 23670040222, 23684829091,
  23699038594, 23712669347, 23725721949, 23738197010, 23750095120, 23761416912, 23772162937, 23782333634, 23791929484, 23800950950,
  23809399017, 23817273654, 23824575295, 23831304354, 23837461226, 23843046284, 23848059882, 23852502353, 23856374009, 23859675107,
  23862405918, 23864566691, 23866157654, 23867179013, 23867630954, 23867513603, 23866827102, 23865571570, 23863747103, 23861353775,
  23858391600, 23854860605, 23850760796, 23846092154, 23840854636, 23835048176, 23828672683, 23821728042, 23814214072, 23806130607,
  23797477458, 23788254407, 23778461212, 23768097605, 23757163799, 23745660406, 23733586979, 23720943129, 23707728352, 23693942115,
  23679583944, 23664653246, 23649149398, 23633072297, 23616421255, 23599195549, 23581394426, 23563017099, 23544062747, 23524530516,
  23504419616, 23483729121, 23462458069, 23440605461, 23418170366, 23395151708, 23371548372, 23347359312, 23322583332, 23297219527,
  23271266727, 23244723603, 23217588782, 23189860845, 23161538325, 23132619829, 23103103793, 23072988600, 23042272583, 23010954020,
  22979031266, 22946502487, 22913365791, 22879619226, 22845260976, 22810289069, 22774701162, 22738495162, 22701668833, 22664219738,
  22626145604, 22587443820, 22548111997, 22508147327, 22467547141, 22426308619, 22384428835, 22341904788, 22298733353, 22254911275,
  22210435208, 22165301687, 22119507125, 22073047817, 22025919892, 21978119478, 21929642404, 21880484336, 21830640771, 21780107024,
  21728878214, 21676949257, 21624314845, 21570969436, 21516907233, 21462122231, 21406608040, 21350357949, 21293364894, 21235621423,
  21177119658, 21117851251, 21057807326, 20996978445, 20935354458, 20872924452, 20809676630, 20745598156, 20680674966, 20614891486,
  20548230283, 20480671539, 20412191414, 20343326924, 20274076365, 20204438005, 20134410104, 20064052501, 19993392441, 19922335504,
  19850879887, 19779019501, 19706756772, 19634089840, 19561016824, 19487535824, 19413640533, 19339333402, 19264612471, 19189475757,
  19113921259, 19037942432, 18961532645, 18884698942, 18807448449, 18729760554, 18651628399, 18573068532, 18494074060, 18414647523,
  18334810611, 18254527548, 18173791190, 18092604028, 18010973491, 17928887373, 17846343244, 17763338635, 17679871069, 17595938027,
  17511542062, 17426680626, 17341345965, 17255535423, 17169251588, 17082491771, 16995263893, 16907554571, 16819344818, 16730642574,
  16641444955, 16551842653, 16461661365, 16370981374, 16279799666, 16188113184, 16095918831, 16003213465, 15909993901, 15816256909,
  15721993312, 15627205693, 15531890681, 15436044855, 15339664745, 15242746827, 15145281336, 15047270840, 14948711654, 14849600049,
  14749932213, 14649697819, 14548899423, 14447533056, 14345594659, 14243080119, 14139985256, 14036305823, 13932037499, 13827168964,
  13721702687, 13615634125, 13508958654, 13401671569, 13293768084, 13185331099, 13076428987, 12966880403, 12856694954, 12745852356,
  12634347102, 12522188973, 12409356875, 12295845008, 12181742482, 12066948098, 11951455668, 11835258909, 11718351376, 11600726505,
  11482377612, 11363314986, 11243514457, 11122968895, 11001670975, 10879631243, 10756824009, 10633241474, 10508894337, 10383755650,
  10257874595, 10131204303, 10003716507, 9875402191, 9746252065, 9616256621, 9485426956, 9353732145, 9221161894, 9087705649,
  8953352514, 8818113786, 8681955435, 8544865589, 8406832043, 8267876521, 8127969854, 7987046641, 7845147410, 7702245667,
  7558304277, 7413349075, 7267319878, 7120252085, 6972071274, 6822798619, 6672405299, 6520870461, 6368178163, 6214304097,
  6059222750, 5902915186, 5745357730, 5586525839, 5426395743, 5264935081, 5102139764, 4937954404, 4772347111, 4605284261,
  4436730048, 4266646200, 4094992852, 3921726356, 3746801184, 3570167884, 3391784884, 3211580181, 3029491817, 2845452585,
  2659388759, 2471219413, 2280855846, 2088199172, 1893143439, 1695557075, 1495298519, 1292204900, 1086085610, 876716695,
  663824347, 447073205, 226035641, 0]

private def c172_out : List Nat :=
[0, 167817505, 335044150, 501679950, 667724920, 833179074, 998042424, 1162314982, 1325996758, 1489087760,
  1651587995, 1813497470, 1974816188, 2135544152, 2295681362, 2455227818, 2614183516, 2772548452, 2930322618, 3087506005,
  3244098602, 3400100395, 3555511368, 3710331501, 3864560774, 4018199161, 4171246636, 4323703168, 4475568723, 4626843265,
  4777526754, 4927619146, 5077120393, 5226030444, 5374349243, 5522076730, 5669212841, 5815757508, 5961710656, 6107072207,
  6251842077, 6396020176, 6539606409, 6682600675, 6825002865, 6966812864, 7108030550, 7248655794, 7388688458, 7528128395,
  7666975449, 7805229474, 7942890330, 8079957888, 8216432027, 8352312635, 8487599613, 8622292868, 8756392315, 8889897878,
  9022809486, 9155127078, 9286850597, 9417979995, 9548515230, 9678456267, 9807803077, 9936555638, 10064713933, 10192277953,
  10319247692, 10445623152, 10571404340, 10696591269, 10821183956, 10945182423, 11068586699, 11191396816, 11313612814, 11435234736,
  11556262629, 11676696546, 11796536543, 11915782681, 12034435023, 12152493638, 12269958598, 12386829978, 12503107857, 12618792317,
  12733883444, 12848381326, 12962286054, 13075597722, 13188316428, 13300442272, 13411975356, 13522915783, 13633263661, 13743019100,
  13852182212, 13960753108, 14068731903, 14176118713, 14282913655, 14389116847, 14494728410, 14599748465, 14704177133, 14808014537,
  14911260801, 15013916049, 15115980405, 15217453994, 15318336941, 15418629372, 15518331411, 15617443182, 15715964811, 15813896421,
  15911238135, 16007990076, 16104152366, 16199725126, 16294708475, 16389102532, 16482907414, 16576123237, 16668750114, 16760788158,
  16852237478, 16943098183, 17033370378, 17123054170, 17212149668, 17300656979, 17388576205, 17475907447, 17562650801, 17648806359,
  17734374211, 17819354441, 17903747132, 17987552364, 18070770211, 18153400743, 18235444024, 18316900114, 18397769067, 18478050932,
  18557745753, 18636853567, 18715374407, 18793308298, 18870655260, 18947415307, 19023588445, 19099174674, 19174173989, 19248586378,
  19322411821, 19395650291, 19468301752, 19540366160, 19611843463, 19682733600, 19753036502, 19822752089, 19891880274, 19960420958,
  20028374034, 20095739384, 20162516879, 20228706381, 20294307741, 20359320796, 20423745374, 20487581289, 20550828343, 20613486326,
  20675555013, 20737034168, 20797923539, 20858222860, 20917931850, 20977050213, 21035577637, 21093513794, 21150858339, 21207610910,
  21263771126, 21319338587, 21374312875, 21428693551, 21482480157, 21535672212, 21588269214, 21640270638, 21691675933, 21742484524,
  21792695810, 21842309161, 21891323921, 21939739402, 21987554887, 22034769624, 22081382827, 22127393675, 22172801306, 22217604819,
  22261803269, 22305395665, 22348380966, 22390758080, 22432525857, 22473683084, 22514228482, 22554160697, 22593478293, 22632179739,
  22670263400, 22707727510, 22744573437, 22780802531, 22816416123, 22851415527, 22885802396, 22919578534, 22952745184, 22985303571,
  23017254879, 23048600298, 23079341000, 23109478141, 23139012857, 23167946242, 23196279398, 23224013409, 23251149341, 23277688242,
  23303631116, 23328978923, 23353732658, 23377893352, 23401461909, 23424439190, 23446826145, 23468623680, 23489832709, 23510454268,
  23530489179, 23549938217, 23568802167, 23587081853, 23604778024, 23621891409, 23638422719, 23654372647, 23669741866, 23684531061,
  23698740899, 23712371996, 23725424951, 23737900373, 23749798852, 23761121022, 23771867434, 23782038526, 23791634779, 23800656656,
  23809105143, 23816980207, 23824282283, 23831011786, 23837169109, 23842754627, 23847768692, 23852211638, 23856083777, 23859385366,
  23862116675, 23864277954, 23865869431, 23866891312, 23867343782, 23867226968, 23866541011, 23865286030, 23863462122, 23861069361,
  23858107759, 23854577345, 23850478124, 23845810077, 23840573162, 23834767312, 23828392436, 23821448418, 23813935078, 23805852251,
  23797199746, 23787977346, 23778184809, 23767821866, 23756888732, 23745386017, 23733313275, 23720670116, 23707456037, 23693670504,
  23679313044, 23664383063, 23648879938, 23632803568, 23616153262, 23598928299, 23581127925, 23562751353, 23543797763, 23524266300,
  23504156174, 23483466459, 23462196193, 23440344377, 23417910080, 23394892226, 23371289700, 23347101456, 23322326297, 23296963320,
  23271011353, 23244469068, 23217335092, 23189608005, 23161286341, 23132368707, 23102853538, 23072739218, 23042024079, 23010706400,
  22978784535, 22946256651, 22913120855, 22879375195, 22845017856, 22810046865, 22774459879, 22738254805, 22701429408, 22663981250,
  22625908058, 22587207221, 22547876350, 22507912637, 22467313413, 22426075858, 22384197046, 22341673976, 22298503523, 22254682432,
  22210207356, 22165074831, 22119281270, 22072822968, 22025696054, 21977896656, 21929420602, 21880263559, 21830421023, 21779888310,
  21728660539, 21676732625, 21624099261, 21570754905, 21516693759, 21461909818, 21406396693, 21350147672, 21293155691, 21235413299,
  21176912617, 21117645297, 21057602464, 20996774679, 20935151792, 20872722890, 20809476177, 20745398816, 20680476743, 20614694384,
  20548034306, 20480476691, 20411997699, 20343134342, 20273884915, 20204247687, 20134220918, 20063864447, 19993205520, 19922149716,
  19850695232, 19778835979, 19706574382, 19633908582, 19560836699, 19487356832, 19413462674, 19339156676, 19264436877, 19189301296,
  19113747931, 19037770236, 18961361582, 18884529011, 18807279650, 18729592888, 18651461866, 18572903132, 18493909793, 18414484389,
  18334648610, 18254366680, 18173631454, 18092445425, 18010816020, 17928731035, 17846188039, 17763184563, 17679718130, 17595786220,
  17511391388, 17426531085, 17341197557, 17255388148, 17169105446, 17082346762, 16995120016, 16907411827, 16819203207, 16730502096,
  16641305609, 16551704440, 16461524285, 16370845427, 16279664852, 16187979503, 16095786283, 16003082050, 15909863619, 15816127760,
  15721865296, 15627078810, 15531764931, 15435920238, 15339541261, 15242624476, 15145160118, 15047150755, 14948592702, 14849482230,
  14749815527, 14649582266, 14548785003, 14447419769, 14345482505, 14242969098, 14139875368, 14036197067, 13931929875, 13827062473,
  13721597329, 13615529900, 13508855562, 13401569610, 13293667257, 13185231405, 13076330425, 12966782974, 12856598658, 12745757193,
  12634253072, 12522096076, 12409265111, 12295754377, 12181652984, 12066859732, 11951368435, 11835172808, 11718266407, 11600642669,
  11482294909, 11363233416, 11243434020, 11122889591, 11001592804, 10879554205, 10756748104, 10633166702, 10508820698, 10383683144,
  10257803222, 10131134063, 10003647400, 9875334217, 9746185224, 9616190912, 9485362379, 9353668701, 9221099583, 9087644470,
  8953292468, 8818054873, 8681897655, 8544808942, 8406776529, 8267822140, 8127916606, 7986994526, 7845096428, 7702195818,
  7558255561, 7413301492, 7267273428, 7120206768, 6972027090, 6822755568, 6672363381, 6520829676, 6368138511, 6214265578,
  6059185363, 5902878932, 5745322609, 5586491851, 5426362887, 5264903358, 5102109174, 4937924947, 4772318787, 4605257070,
  4436703990, 4266621275, 4094969060, 3921703697, 3746779658, 3570147491, 3391765624, 3211562054, 3029474823, 2845436724,
  2659374031, 2471205818, 2280843384, 2088187843, 1893133243, 1695548012, 1495290589, 1292198103, 1086079946, 876712164,
  663820948, 447070939, 226034508, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 563 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 433 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98771688 99537360 1000000 tailC_130_1024 433 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 287879391190 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    287879391190 * 765672 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 563, (runPrimalTours 563 130 1024 100 (gsInitList180 563)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 563) (b := 130) (epsP := 1024) (s_sub_b := 433) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98771688) (bp := 99537360) (p := 765672) (q := 1000000)
    (D := 1000000000) (A := 287879391190) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 563 170 44000 7 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 393) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 563 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 392) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 563 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 391) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 563 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 391) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 563 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 563 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 563 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 563 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 563 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 563 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 563 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 563 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 167817458 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 563 W14_D_FIN W14_EPS_172 (runCone 563 w14OuterCone c172_out) = 167817458 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 167817458 D24 (1486137 * 1486137) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 563 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 563 563 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 563 563 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 563, (gsSchedUQ24_180 563 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 563 w14OuterStages = (runPrimalTours 563 172 W14_EPS_172 22 (runPrimalTours 563 171 W14_EPS_172 2 (runPrimalTours 563 170 W14_EPS_172 7 (runPrimalTours 563 130 W14_EPS_PRE 100 (gsInitList180 563))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 563 w14OuterStages = (runPrimalTours 563 172 44000 22 (runPrimalTours 563 171 44000 2 (runPrimalTours 563 170 44000 7 (runPrimalTours 563 130 1024 100 (gsInitList180 563))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 563, (runPrimalTours 563 170 44000 7 (runPrimalTours 563 130 1024 100 (gsInitList180 563))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 7 h_stage0_le r hr
  have h2 : ∀ r ≤ 563, (runPrimalTours 563 171 44000 2 (runPrimalTours 563 170 44000 7 (runPrimalTours 563 130 1024 100 (gsInitList180 563)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 563 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 563) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 563) (le_refl 563)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 563) (le_refl 563)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 167817458 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 563 W14_D_FIN W14_EPS_172
            (runCone 563 w14OuterCone (gsSchedUQ24_180 563 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 563 W14_D_FIN W14_EPS_172 (runCone 563 w14OuterCone c172_out) := hmono_n
      _ = 167817458 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((167817458 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1486137 * 1486137 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
