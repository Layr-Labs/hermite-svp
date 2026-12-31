import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 614` Hermite Multiplier (`gamma = 2320272 / 10000 = 232.027200`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x1 -> 170x6 -> 171x4 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `182765556` (`gamma_exact = 232.023352 <= 232.027200`).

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
def W14_GAMMA_NUM : Nat := 2320272
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1548369344, 3091686912, 4629952704, 6163166720, 7691328960, 9214439424, 10732498112, 12245505024, 13753460160,
  15256363520, 16754215104, 18247014912, 19734762944, 21217459200, 22695103680, 24167696384, 25635237312, 27097726464, 28555163840,
  30007549440, 31454883264, 32897165312, 34334395584, 35766574080, 37193700800, 38615775744, 40032798912, 41444770304, 42851689920,
  44253557760, 45650373824, 47042138112, 48428850624, 49810511360, 51187120320, 52558677504, 53925182912, 55286636544, 56643038400,
  57994388480, 59340686784, 60681933312, 62018128064, 63349271040, 64675362240, 65996401664, 67312389312, 68623325184, 69929209280,
  71230041600, 72525822144, 73816550912, 75102227904, 76382853120, 77658426560, 78928948224, 80194418112, 81454836224, 82710202560,
  83960517120, 85205779904, 86445990912, 87681150144, 88911257600, 90136313280, 91356317184, 92571269312, 93781169664, 94986018240,
  96185815040, 97380560064, 98570253312, 99754894784, 100934484480, 102109022400, 103278508544, 104442942912, 105602325504, 106756656320,
  107905935360, 109050162624, 110189338112, 111323461824, 112452533760, 113576553920, 114695522304, 115809438912, 116918303744, 118022116800,
  119120878080, 120214587584, 121303245312, 122386851264, 123465405440, 124538907840, 125607358464, 126670757312, 127729104384, 128782399680,
  129830643200, 130873834944, 131911974912, 132945063104, 133973099520, 134996084160, 136014017024, 137026898112, 138034727424, 139037504960,
  140035230720, 141027904704, 142015526912, 142998097344, 143975616000, 144948082880, 145915497984, 146877861312, 147835172864, 148787432640,
  149734640640, 150676796864, 151613901312, 152545953984, 153472954880, 154394904000, 155311801344, 156223646912, 157130440704, 158032182720,
  158928872960, 159820511424, 160707098112, 161588633024, 162465116160, 163336547520, 164202927104, 165064254912, 165920530944, 166771755200,
  167617927680, 168459048384, 169295117312, 170126134464, 170952099840, 171773013440, 172588875264, 173399685312, 174205443584, 175006150080,
  175801804800, 176592407744, 177377958912, 178158458304, 178933905920, 179704301760, 180469645824, 181229938112, 181985178624, 182735367360,
  183480504320, 184220589504, 184955622912, 185685604544, 186410534400, 187130412480, 187845238784, 188555013312, 189259736064, 189959407040,
  190654026240, 191343593664, 192028109312, 192707573184, 193381985280, 194051345600, 194715654144, 195374910912, 196029115904, 196678269120,
  197322370560, 197961420224, 198595418112, 199224364224, 199848258560, 200467101120, 201080891904, 201689630912, 202293318144, 202891953600,
  203485537280, 204074069184, 204657549312, 205235977664, 205809354240, 206377679040, 206940952064, 207499173312, 208052342784, 208600460480,
  209143526400, 209681540544, 210214502912, 210742413504, 211265272320, 211783079360, 212295834624, 212803538112, 213306189824, 213803789760,
  214296337920, 214783834304, 215266278912, 215743671744, 216216012800, 216683302080, 217145539584, 217602725312, 218054859264, 218501941440,
  218943971840, 219380950464, 219812877312, 220239752384, 220661575680, 221078347200, 221490066944, 221896734912, 222298351104, 222694915520,
  223086428160, 223472889024, 223854298112, 224230655424, 224601960960, 224968214720, 225329416704, 225685566912, 226036665344, 226382712000,
  226723706880, 227059649984, 227390541312, 227716380864, 228037168640, 228352904640, 228663588864, 228969221312, 229269801984, 229565330880,
  229855808000, 230141233344, 230421606912, 230696928704, 230967198720, 231232416960, 231492583424, 231747698112, 231997761024, 232242772160,
  232482731520, 232717639104, 232947494912, 233172298944, 233392051200, 233606751680, 233816400384, 234020997312, 234220542464, 234415035840,
  234604477440, 234788867264, 234968205312, 235142491584, 235311726080, 235475908800, 235635039744, 235789118912, 235938146304, 236082121920,
  236221045760, 236354917824, 236483738112, 236607506624, 236726223360, 236839888320, 236948501504, 237052062912, 237150572544, 237244030400,
  237332436480, 237415790784, 237494093312, 237567344064, 237635543040, 237698690240, 237756785664, 237809829312, 237857821184, 237900761280,
  237938649600, 237971486144, 237999270912, 238022003904, 238039685120, 238052314560, 238059892224, 238062418112, 238059892224, 238052314560,
  238039685120, 238022003904, 237999270912, 237971486144, 237938649600, 237900761280, 237857821184, 237809829312, 237756785664, 237698690240,
  237635543040, 237567344064, 237494093312, 237415790784, 237332436480, 237244030400, 237150572544, 237052062912, 236948501504, 236839888320,
  236726223360, 236607506624, 236483738112, 236354917824, 236221045760, 236082121920, 235938146304, 235789118912, 235635039744, 235475908800,
  235311726080, 235142491584, 234968205312, 234788867264, 234604477440, 234415035840, 234220542464, 234020997312, 233816400384, 233606751680,
  233392051200, 233172298944, 232947494912, 232717639104, 232482731520, 232242772160, 231997761024, 231747698112, 231492583424, 231232416960,
  230967198720, 230696928704, 230421606912, 230141233344, 229855808000, 229565330880, 229269801984, 228969221312, 228663588864, 228352904640,
  228037168640, 227716380864, 227390541312, 227059649984, 226723706880, 226382712000, 226036665344, 225685566912, 225329416704, 224968214720,
  224601960960, 224230655424, 223854298112, 223472889024, 223086428160, 222694915520, 222298351104, 221896734912, 221490066944, 221078347200,
  220661575680, 220239752384, 219812877312, 219380950464, 218943971840, 218501941440, 218054859264, 217602725312, 217145539584, 216683302080,
  216216012800, 215743671744, 215266278912, 214783834304, 214296337920, 213803789760, 213306189824, 212803538112, 212295834624, 211783079360,
  211265272320, 210742413504, 210214502912, 209681540544, 209143526400, 208600460480, 208052342784, 207499173312, 206940952064, 206377679040,
  205809354240, 205235977664, 204657549312, 204074069184, 203485537280, 202891953600, 202293318144, 201689630912, 201080891904, 200467101120,
  199848258560, 199224364224, 198595418112, 197961420224, 197322370560, 196678269120, 196029115904, 195374910912, 194715654144, 194051345600,
  193381985280, 192707573184, 192028109312, 191343593664, 190654026240, 189959407040, 189259736064, 188555013312, 187845238784, 187130412480,
  186410534400, 185685604544, 184955622912, 184220589504, 183480504320, 182735367360, 181985178624, 181229938112, 180469645824, 179704301760,
  178933905920, 178158458304, 177377958912, 176592407744, 175801804800, 175006150080, 174205443584, 173399685312, 172588875264, 171773013440,
  170952099840, 170126134464, 169295117312, 168459048384, 167617927680, 166771755200, 165920530944, 165064254912, 164202927104, 163336547520,
  162465116160, 161588633024, 160707098112, 159820511424, 158928872960, 158032182720, 157130440704, 156223646912, 155311801344, 154394904000,
  153472954880, 152545953984, 151613901312, 150676796864, 149734640640, 148787432640, 147835172864, 146877861312, 145915497984, 144948082880,
  143975616000, 142998097344, 142015526912, 141027904704, 140035230720, 139037504960, 138034727424, 137026898112, 136014017024, 134996084160,
  133973099520, 132945063104, 131911974912, 130873834944, 129830643200, 128782399680, 127729104384, 126670757312, 125607358464, 124538907840,
  123465405440, 122386851264, 121303245312, 120214587584, 119120878080, 118022116800, 116918303744, 115809438912, 114695522304, 113576553920,
  112452533760, 111323461824, 110189338112, 109050162624, 107905935360, 106756656320, 105602325504, 104442942912, 103278508544, 102109022400,
  100934484480, 99754894784, 98570253312, 97380560064, 96185815040, 94986018240, 93781169664, 92571269312, 91356317184, 90136313280,
  88911257600, 87681150144, 86445990912, 85205779904, 83960517120, 82710202560, 81454836224, 80194418112, 78928948224, 77658426560,
  76382853120, 75102227904, 73816550912, 72525822144, 71230041600, 69929209280, 68623325184, 67312389312, 65996401664, 64675362240,
  63349271040, 62018128064, 60681933312, 59340686784, 57994388480, 56643038400, 55286636544, 53925182912, 52558677504, 51187120320,
  49810511360, 48428850624, 47042138112, 45650373824, 44253557760, 42851689920, 41444770304, 40032798912, 38615775744, 37193700800,
  35766574080, 34334395584, 32897165312, 31454883264, 30007549440, 28555163840, 27097726464, 25635237312, 24167696384, 22695103680,
  21217459200, 19734762944, 18247014912, 16754215104, 15256363520, 13753460160, 12245505024, 10732498112, 9214439424, 7691328960,
  6163166720, 4629952704, 3091686912, 1548369344, 0]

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
[0, 221458384, 442197249, 662216592, 881516410, 1100096699, 1317957456, 1535098678, 1751520361, 1967222503,
  2182205100, 2396468149, 2610011647, 2822835591, 3034939978, 3246324806, 3456990071, 3666935771, 3876161904, 4084668467,
  4292455459, 4499522877, 4705870720, 4911498986, 5116407673, 5320596780, 5524066307, 5726816252, 5928846615, 6130157396,
  6330748594, 6530620210, 6729772244, 6928204697, 7125917569, 7322910862, 7519184577, 7714738716, 7909573281, 8103688275,
  8297083699, 8489759557, 8681715852, 8872952587, 9063469765, 9253267391, 9442345469, 9630704004, 9818343000, 10005262462,
  10191462396, 10376942807, 10561703701, 10745745083, 10929066961, 11111669340, 11293552228, 11474715631, 11655159556, 11834884011,
  12013889003, 12192174540, 12369740629, 12546587279, 12722714497, 12898122291, 13072810669, 13246779640, 13420029211, 13592559390,
  13764370186, 13935461606, 14105833659, 14275486352, 14444419692, 14612633687, 14780128345, 14946903672, 15112959674, 15278296358,
  15442913730, 15606811795, 15769990558, 15932450023, 16094190194, 16255211074, 16415512666, 16575094971, 16733957991, 16892101725,
  17049526172, 17206231330, 17362217196, 17517483765, 17672031032, 17825858989, 17978967628, 18131356939, 18283026909, 18433977525,
  18584208772, 18733720633, 18882513091, 19030586127, 19177939722, 19324573856, 19470488507, 19615683654, 19760159276, 19903915350,
  20046951853, 20189268764, 20330866059, 20471743717, 20611901715, 20751340031, 20890058644, 21028057533, 21165336677, 21301896056,
  21437735651, 21572855443, 21707255414, 21840935547, 21973895827, 22106136238, 22237656766, 22368457399, 22498538124, 22627898931,
  22756539810, 22884460753, 23011661753, 23138142804, 23263903902, 23388945044, 23513266228, 23636867454, 23759748723, 23881910037,
  24003351400, 24124072819, 24244074300, 24363355852, 24481917485, 24599759210, 24716881041, 24833282993, 24948965081, 25063927324,
  25178169740, 25291692350, 25404495176, 25516578241, 25627941570, 25738585188, 25848509123, 25957713402, 26066198056, 26173963114,
  26281008609, 26387334573, 26492941039, 26597828042, 26701995618, 26805443802, 26908172631, 27010182143, 27111472376, 27212043368,
  27311895159, 27411027788, 27509441294, 27607135717, 27704111098, 27800367476, 27895904891, 27990723382, 28084822989, 28178203751,
  28270865706, 28362808892, 28454033346, 28544539105, 28634326203, 28723394675, 28811744554, 28899375871, 28986288656, 29072482937,
  29157958741, 29242716093, 29326755015, 29410075527, 29492677647, 29574561389, 29655726766, 29736173788, 29815902460, 29894912785,
  29973204761, 30050778384, 30127633645, 30203770531, 30279189023, 30353889100, 30427870733, 30501133889, 30573678530, 30645504610,
  30716612079, 30787000879, 30856670945, 30925622205, 30993854578, 31061367977, 31128162305, 31194237455, 31259593311, 31324229747,
  31388146626, 31451343799, 31513821104, 31575578367, 31636615400, 31696931998, 31756527941, 31815402990, 31873556925, 31930989545,
  31987700665, 32043690116, 32098957746, 32153503418, 32207327016, 32260428435, 32312807584, 32364464387, 32415398782, 32465610720,
  32515100166, 32563867098, 32611911506, 32659233392, 32705832769, 32751709663, 32796864109, 32841296155, 32885005857, 32927993281,
  32970258503, 33011801609, 33052622692, 33092721854, 33132099205, 33170754862, 33208688950, 33245901601, 33282392954, 33318163152,
  33353212347, 33387540694, 33421148354, 33454035493, 33486202281, 33517648893, 33548375506, 33578382302, 33607669470, 33636237213,
  33664085733, 33691215236, 33717625927, 33743318012, 33768291697, 33792547189, 33816084692, 33838904416, 33861006569, 33882391357,
  33903058983, 33923009648, 33942243550, 33960760884, 33978561841, 33995646608, 34012015368, 34027668299, 34042605575, 34056827364,
  34070333828, 34083125123, 34095201399, 34106562802, 34117209472, 34127141539, 34136359126, 34144862346, 34152651303, 34159726093,
  34166086800, 34171733499, 34176666253, 34180885113, 34184390119, 34187181299, 34189258668, 34190622225, 34191271959, 34191207845,
  34190429839, 34188937884, 34186731906, 34183811812, 34180177495, 34175828826, 34170765661, 34164987833, 34158495156, 34151287423,
  34143364405, 34134725851, 34125371485, 34115301007, 34104514091, 34093010385, 34080789510, 34067851057, 34054194588, 34039819636,
  34024725700, 34008912247, 33992378707, 33975124473, 33957148902, 33938451308, 33919030965, 33898887102, 33878018901, 33856425497,
  33834105973, 33811059358, 33787284624, 33762780682, 33737546377, 33711580488, 33684881718, 33657448693, 33629279954, 33600373949,
  33570729027, 33540343428, 33509215269, 33477342534, 33444723053, 33411354482, 33377234267, 33342364530, 33306747439, 33270385042,
  33233279226, 33195431923, 33156845029, 33117521123, 33077461423, 33036667756, 32995141911, 32952885640, 32909900658, 32866188643,
  32821751234, 32776590034, 32730706563, 32684102348, 32636778880, 32588737612, 32539979958, 32490507294, 32440320912, 32389422113,
  32337812159, 32285492275, 32232463646, 32178727368, 32124284551, 32069136263, 32013283534, 31956727354, 31899468674, 31841508404,
  31782847415, 31723486483, 31663426398, 31602667909, 31541211723, 31479058506, 31416208882, 31352664108, 31288425957, 31223494793,
  31157871052, 31091555011, 31024546901, 30956847028, 30888455533, 30819372512, 30749598744, 30679134225, 30607978903, 30536132678,
  30463595402, 30390366877, 30316446855, 30241835170, 30166531471, 30090535354, 30013846363, 29936464127, 29858388079, 29779617597,
  29700152147, 29619990991, 29539133775, 29457579787, 29375328104, 29292377740, 29208727647, 29124376709, 29039323907, 28953567990,
  28867107639, 28779941463, 28692067999, 28603485881, 28514193492, 28424189138, 28333471042, 28242037610, 28149887034, 28057017018,
  27963425596, 27869110613, 27774069645, 27678300485, 27581800482, 27484567276, 27386597953, 27287889786, 27188439847, 27088245069,
  26987302288, 26885608176, 26783159236, 26679951852, 26575982253, 26471246510, 26365740542, 26259460049, 26152400735, 26044557910,
  25935926676, 25826501915, 25716278272, 25605250140, 25493411649, 25380756641, 25267278653, 25152970894, 25037826306, 24921837332,
  24804995999, 24687293879, 24568722043, 24449271010, 24328930692, 24207690321, 24085538398, 23962462507, 23838449240, 23713484047,
  23587551032, 23460632708, 23332709634, 23203759965, 23073758792, 22942676417, 22811118394, 22679092645, 22546585791, 22413578847,
  22280079756, 22146085636, 22011687183, 21876710096, 21741234661, 21605257867, 21468776661, 21331787947, 21194288588, 21056275401,
  20917745161, 20778688692, 20639108582, 20499001462, 20358363916, 20217192476, 20075483622, 19933227593, 19790426961, 19647078044,
  19503177117, 19358720372, 19213697487, 19068111021, 18921957010, 18775231398, 18627930077, 18480048872, 18331583540, 18182529764,
  18032876230, 17882625412, 17731772771, 17580313688, 17428243463, 17275557315, 17122338150, 16968654346, 16814324565, 16659358419,
  16503735628, 16347450693, 16190513401, 16032902664, 15874612689, 15715732592, 15556161181, 15395892275, 15234919598, 15073236712,
  14910837062, 14747713970, 14583877734, 14419304192, 14253986222, 14087916508, 13921105604, 13753527831, 13585175399, 13416059016,
  13246151744, 13075502775, 12904065251, 12731810917, 12558730767, 12384815523, 12210055689, 12034462375, 11858004670, 11680672292,
  11502454701, 11323341016, 11143342549, 10962425285, 10780577369, 10597786612, 10414074756, 10229412651, 10043734914, 9857082093,
  9669427716, 9480734668, 9291028808, 9100249976, 8908433596, 8715505273, 8521486207, 8326347607, 8130068651, 7932633428,
  7734017665, 7534195885, 7333149190, 7130853946, 6927285654, 6722420589, 6516226440, 6308699171, 6099783451, 5889447451,
  5677657612, 5464378201, 5249571024, 5033196300, 4815210474, 4595568121, 4374219902, 4151124371, 3926209664, 3699413982,
  3470670298, 3239905089, 3007037666, 2771979603, 2534632340, 2294890315, 2052622435, 1807687734, 1559924109, 1309141976,
  1055118813, 797582960, 536202638, 270557382, 0]

private def eVec130 : List Nat :=
[0, 7095837, 14175064, 21237527, 28283071, 35311542, 42322788, 49316656, 56292996, 63251658,
  70192491, 77115347, 84020079, 90906539, 97774582, 104624061, 111454833, 118266755, 125059683, 131833475,
  138587991, 145323091, 152038634, 158734484, 165410502, 172066552, 178702497, 185318204, 191913537, 198488364,
  205042552, 211575971, 218088489, 224579977, 231050306, 237499348, 243926976, 250333064, 256717488, 263080121,
  269420842, 275739528, 282036056, 288310306, 294562159, 300791495, 306998196, 313182145, 319343225, 325481323,
  331596322, 337688109, 343756572, 349801599, 355823079, 361820902, 367794958, 373745141, 379671342, 385573455,
  391451376, 397304998, 403134219, 408938935, 414719046, 420474450, 426205046, 431910737, 437591424, 443247008,
  448877395, 454482488, 460062194, 465616417, 471145066, 476648048, 482125273, 487576651, 493002091, 498401507,
  503774810, 509121915, 514442734, 519737185, 525005182, 530246644, 535461488, 540649633, 545810998, 550945505,
  556053074, 561133629, 566187093, 571213389, 576212444, 581184182, 586128531, 591045419, 595934774, 600796525,
  605630604, 610436941, 615215468, 619966118, 624688826, 629383527, 634050156, 638688649, 643298945, 647880983,
  652434700, 656960039, 661456940, 665925346, 670365199, 674776444, 679159026, 683512891, 687837986, 692134259,
  696401658, 700640133, 704849636, 709030117, 713181529, 717303827, 721396963, 725460894, 729495576, 733500966,
  737477023, 741423705, 745340974, 749228788, 753087112, 756915907, 760715138, 764484769, 768224767, 771935096,
  775615726, 779266625, 782887762, 786479107, 790040631, 793572308, 797074109, 800546009, 803987983, 807400007,
  810782056, 814134110, 817456145, 820748143, 824010082, 827241945, 830443713, 833615368, 836756896, 839868280,
  842949506, 846000561, 849021432, 852012107, 854972574, 857902824, 860802848, 863672637, 866512183, 869321479,
  872100520, 874849301, 877567817, 880256064, 882914040, 885541743, 888139172, 890706327, 893243208, 895749817,
  898226155, 900672226, 903088033, 905473580, 907828874, 910153919, 912448723, 914713292, 916947636, 919151763,
  921325683, 923469406, 925582944, 927666308, 929719511, 931742566, 933735488, 935698291, 937630991, 939533603,
  941406145, 943248634, 945061088, 946843526, 948595968, 950318434, 952010944, 953673521, 955306186, 956908963,
  958481874, 960024943, 961538197, 963021659, 964475355, 965899313, 967293559, 968658122, 969993029, 971298310,
  972573993, 973820110, 975036691, 976223767, 977381369, 978509532, 979608286, 980677666, 981717707, 982728445,
  983709916, 984662159, 985585213, 986479119, 987343918, 988179654, 988986370, 989764110, 990512921, 991232850,
  991923945, 992586253, 993219826, 993824714, 994400968, 994948641, 995467786, 995958459, 996420713, 996854606,
  997260193, 997637532, 997986682, 998307703, 998600653, 998865594, 999102586, 999311693, 999492977, 999646502,
  999772331, 999870530, 999941163, 999984298, 1000000000, 999988337, 999949378, 999883190, 999789842, 999669404,
  999521947, 999347540, 999146256, 998918165, 998663340, 998381853, 998073778, 997739188, 997378157, 996990760,
  996577071, 996137165, 995671118, 995179007, 994660908, 994116896, 993547050, 992951448, 992330166, 991683283,
  991010877, 990313028, 989589813, 988841314, 988067608, 987268777, 986444900, 985596057, 984722330, 983823799,
  982900546, 981952651, 980980197, 979983265, 978961936, 977916294, 976846420, 975752398, 974634309, 973492236,
  972326263, 971136472, 969922947, 968685772, 967425028, 966140802, 964833175, 963502232, 962148057, 960770733,
  959370345, 957946977, 956500714, 955031639, 953539837, 952025392, 950488389, 948928912, 947347045, 945742874,
  944116483, 942467957, 940797379, 939104836, 937390410, 935654188, 933896253, 932116691, 930315585, 928493021,
  926649082, 924783854, 922897421, 920989867, 919061276, 917111734, 915141324, 913150131, 911138238, 909105730,
  907052691, 904979205, 902885355, 900771226, 898636902, 896482465, 894307999, 892113659, 889899598, 887665966,
  885412915, 883140594, 880849151, 878538734, 876209487, 873861557, 871495087, 869110219, 866707095, 864285855,
  861846639, 859389585, 856914831, 854422511, 851912762, 849385718, 846841512, 844280275, 841702138, 839107233,
  836495686, 833867628, 831223184, 828562481, 825885644, 823192796, 820484062, 817759562, 815019420, 812263754,
  809492684, 806706329, 803904806, 801088233, 798256724, 795410395, 792549359, 789673730, 786783620, 783879141,
  780960402, 778027515, 775080586, 772119726, 769145039, 766156634, 763154616, 760139088, 757110156, 754067922,
  751012489, 747943958, 744862430, 741768005, 738660781, 735540859, 732408334, 729263305, 726105867, 722936115,
  719754146, 716560052, 713353926, 710135862, 706905951, 703664284, 700410952, 697146045, 693869651, 690581858,
  687282756, 683972430, 680650966, 677318451, 673974970, 670620607, 667255445, 663879568, 660493058, 657095997,
  653688466, 650270545, 646842315, 643403855, 639955244, 636496559, 633027878, 629549278, 626060835, 622562625,
  619054723, 615537205, 612010142, 608473610, 604927681, 601372426, 597807919, 594234230, 590651430, 587059588,
  583458775, 579849059, 576230509, 572603193, 568967178, 565322531, 561669319, 558007607, 554337461, 550658946,
  546972125, 543277064, 539573825, 535862472, 532143066, 528415670, 524680344, 520937151, 517186151, 513427403,
  509660967, 505886903, 502105269, 498316123, 494519523, 490715527, 486911531, 483107535, 479303539, 475499543,
  471695547, 467891551, 464087555, 460283559, 456479563, 452675567, 448871571, 445067575, 441263579, 437459583,
  433655587, 429851591, 426047595, 422243599, 418439603, 414635607, 410831611, 407027615, 403223619, 399419623,
  395615627, 391811631, 388007635, 384203639, 380399643, 376595647, 372791651, 368987655, 365183659, 361379663,
  357575667, 353771671, 349967675, 346163679, 342359683, 338555687, 334751691, 330947695, 327143699, 323339703,
  319535707, 315731711, 311927715, 308123719, 304319723, 300515727, 296711731, 292907735, 289103739, 285299743,
  281495747, 277691751, 273887755, 270083759, 266279763, 262475767, 258671771, 254867775, 251063779, 247259783,
  243455787, 239651791, 235847795, 232043799, 228239803, 224435807, 220631811, 216827815, 213023819, 209219823,
  205415827, 201611831, 197807835, 194003839, 190199843, 186395847, 182591851, 178787855, 174983859, 171179863,
  167375867, 163571871, 159767874, 155963877, 152159880, 148355883, 144551886, 140747889, 136943892, 133139895,
  129335898, 125531901, 121727904, 117923907, 114119910, 110315913, 106511916, 102707919, 98903922, 95099925,
  91295928, 87491931, 83687934, 79883937, 76079940, 72275943, 68471946, 64667949, 60863952, 57059955,
  53255958, 49451961, 45647964, 41843967, 38039970, 34235973, 30431976, 26627979, 22823982, 19019985,
  15215988, 11411991, 7607994, 3803997, 0]

private def u130 : List Nat :=
[0, 221458385, 442197250, 662216593, 881516411, 1100096700, 1317957457, 1535098679, 1751520362, 1967222504,
  2182205101, 2396468150, 2610011648, 2822835592, 3034939979, 3246324807, 3456990072, 3666935772, 3876161905, 4084668468,
  4292455460, 4499522878, 4705870721, 4911498987, 5116407674, 5320596781, 5524066308, 5726816253, 5928846616, 6130157397,
  6330748595, 6530620211, 6729772245, 6928204698, 7125917570, 7322910863, 7519184578, 7714738717, 7909573282, 8103688276,
  8297083700, 8489759558, 8681715853, 8872952588, 9063469766, 9253267392, 9442345470, 9630704005, 9818343001, 10005262463,
  10191462397, 10376942808, 10561703702, 10745745084, 10929066962, 11111669341, 11293552229, 11474715632, 11655159557, 11834884012,
  12013889004, 12192174541, 12369740630, 12546587280, 12722714498, 12898122292, 13072810670, 13246779641, 13420029212, 13592559391,
  13764370187, 13935461607, 14105833660, 14275486353, 14444419693, 14612633688, 14780128346, 14946903673, 15112959675, 15278296359,
  15442913731, 15606811796, 15769990559, 15932450024, 16094190195, 16255211075, 16415512667, 16575094972, 16733957992, 16892101726,
  17049526173, 17206231331, 17362217197, 17517483766, 17672031033, 17825858990, 17978967629, 18131356940, 18283026910, 18433977526,
  18584208773, 18733720634, 18882513092, 19030586128, 19177939723, 19324573857, 19470488508, 19615683655, 19760159277, 19903915351,
  20046951854, 20189268765, 20330866060, 20471743718, 20611901716, 20751340032, 20890058645, 21028057534, 21165336678, 21301896057,
  21437735652, 21572855444, 21707255415, 21840935548, 21973895828, 22106136239, 22237656767, 22368457400, 22498538125, 22627898932,
  22756539811, 22884460754, 23011661754, 23138142805, 23263903903, 23388945045, 23513266229, 23636867455, 23759748724, 23881910038,
  24003351401, 24124072820, 24244074301, 24363355853, 24481917486, 24599759211, 24716881042, 24833282994, 24948965082, 25063927325,
  25178169741, 25291692351, 25404495177, 25516578242, 25627941571, 25738585189, 25848509124, 25957713403, 26066198057, 26173963115,
  26281008610, 26387334574, 26492941040, 26597828043, 26701995619, 26805443803, 26908172632, 27010182144, 27111472377, 27212043369,
  27311895160, 27411027789, 27509441295, 27607135718, 27704111099, 27800367477, 27895904892, 27990723383, 28084822990, 28178203752,
  28270865707, 28362808893, 28454033347, 28544539106, 28634326204, 28723394676, 28811744555, 28899375872, 28986288657, 29072482938,
  29157958742, 29242716094, 29326755016, 29410075528, 29492677648, 29574561390, 29655726767, 29736173789, 29815902461, 29894912786,
  29973204762, 30050778385, 30127633646, 30203770532, 30279189024, 30353889101, 30427870734, 30501133890, 30573678531, 30645504611,
  30716612080, 30787000880, 30856670946, 30925622206, 30993854579, 31061367978, 31128162306, 31194237456, 31259593312, 31324229748,
  31388146627, 31451343800, 31513821105, 31575578368, 31636615401, 31696931999, 31756527942, 31815402991, 31873556926, 31930989546,
  31987700666, 32043690117, 32098957747, 32153503419, 32207327017, 32260428436, 32312807585, 32364464388, 32415398783, 32465610721,
  32515100167, 32563867099, 32611911507, 32659233393, 32705832770, 32751709664, 32796864110, 32841296156, 32885005858, 32927993282,
  32970258504, 33011801610, 33052622693, 33092721855, 33132099206, 33170754863, 33208688951, 33245901602, 33282392955, 33318163153,
  33353212348, 33387540695, 33421148355, 33454035494, 33486202282, 33517648894, 33548375507, 33578382303, 33607669471, 33636237214,
  33664085734, 33691215237, 33717625928, 33743318013, 33768291698, 33792547190, 33816084693, 33838904417, 33861006570, 33882391358,
  33903058984, 33923009649, 33942243551, 33960760885, 33978561842, 33995646609, 34012015369, 34027668300, 34042605576, 34056827365,
  34070333829, 34083125124, 34095201400, 34106562803, 34117209473, 34127141540, 34136359127, 34144862347, 34152651304, 34159726094,
  34166086801, 34171733500, 34176666254, 34180885114, 34184390120, 34187181300, 34189258669, 34190622226, 34191271960, 34191207846,
  34190429840, 34188937885, 34186731907, 34183811813, 34180177496, 34175828827, 34170765662, 34164987834, 34158495157, 34151287424,
  34143364406, 34134725852, 34125371486, 34115301008, 34104514092, 34093010386, 34080789511, 34067851058, 34054194589, 34039819637,
  34024725701, 34008912248, 33992378708, 33975124474, 33957148903, 33938451309, 33919030966, 33898887103, 33878018902, 33856425498,
  33834105974, 33811059359, 33787284625, 33762780683, 33737546378, 33711580489, 33684881719, 33657448694, 33629279955, 33600373950,
  33570729028, 33540343429, 33509215270, 33477342535, 33444723054, 33411354483, 33377234268, 33342364531, 33306747440, 33270385043,
  33233279227, 33195431924, 33156845030, 33117521124, 33077461424, 33036667757, 32995141912, 32952885641, 32909900659, 32866188644,
  32821751235, 32776590035, 32730706564, 32684102349, 32636778881, 32588737613, 32539979959, 32490507295, 32440320913, 32389422114,
  32337812160, 32285492276, 32232463647, 32178727369, 32124284552, 32069136264, 32013283535, 31956727355, 31899468675, 31841508405,
  31782847416, 31723486484, 31663426399, 31602667910, 31541211724, 31479058507, 31416208883, 31352664109, 31288425958, 31223494794,
  31157871053, 31091555012, 31024546902, 30956847029, 30888455534, 30819372513, 30749598745, 30679134226, 30607978904, 30536132679,
  30463595403, 30390366878, 30316446856, 30241835171, 30166531472, 30090535355, 30013846364, 29936464128, 29858388080, 29779617598,
  29700152148, 29619990992, 29539133776, 29457579788, 29375328105, 29292377741, 29208727648, 29124376710, 29039323908, 28953567991,
  28867107640, 28779941464, 28692068000, 28603485882, 28514193493, 28424189139, 28333471043, 28242037611, 28149887035, 28057017019,
  27963425597, 27869110614, 27774069646, 27678300486, 27581800483, 27484567277, 27386597954, 27287889787, 27188439848, 27088245070,
  26987302289, 26885608177, 26783159237, 26679951853, 26575982254, 26471246511, 26365740543, 26259460050, 26152400736, 26044557911,
  25935926677, 25826501916, 25716278273, 25605250141, 25493411650, 25380756642, 25267278654, 25152970895, 25037826307, 24921837333,
  24804996000, 24687293880, 24568722044, 24449271011, 24328930693, 24207690322, 24085538399, 23962462508, 23838449241, 23713484048,
  23587551033, 23460632709, 23332709635, 23203759966, 23073758793, 22942676418, 22811118395, 22679092646, 22546585792, 22413578848,
  22280079757, 22146085637, 22011687184, 21876710097, 21741234662, 21605257868, 21468776662, 21331787948, 21194288589, 21056275402,
  20917745162, 20778688693, 20639108583, 20499001463, 20358363917, 20217192477, 20075483623, 19933227594, 19790426962, 19647078045,
  19503177118, 19358720373, 19213697488, 19068111022, 18921957011, 18775231399, 18627930078, 18480048873, 18331583541, 18182529765,
  18032876231, 17882625413, 17731772772, 17580313689, 17428243464, 17275557316, 17122338151, 16968654347, 16814324566, 16659358420,
  16503735629, 16347450694, 16190513402, 16032902665, 15874612690, 15715732593, 15556161182, 15395892276, 15234919599, 15073236713,
  14910837063, 14747713971, 14583877735, 14419304193, 14253986223, 14087916509, 13921105605, 13753527832, 13585175400, 13416059017,
  13246151745, 13075502776, 12904065252, 12731810918, 12558730768, 12384815524, 12210055690, 12034462376, 11858004671, 11680672293,
  11502454702, 11323341017, 11143342550, 10962425286, 10780577370, 10597786613, 10414074757, 10229412652, 10043734915, 9857082094,
  9669427717, 9480734669, 9291028809, 9100249977, 8908433597, 8715505274, 8521486208, 8326347608, 8130068652, 7932633429,
  7734017666, 7534195886, 7333149191, 7130853947, 6927285655, 6722420590, 6516226441, 6308699172, 6099783452, 5889447452,
  5677657613, 5464378202, 5249571025, 5033196301, 4815210475, 4595568122, 4374219903, 4151124372, 3926209665, 3699413983,
  3470670299, 3239905090, 3007037667, 2771979604, 2534632341, 2294890316, 2052622436, 1807687735, 1559924110, 1309141977,
  1055118814, 797582961, 536202639, 270557383, 0]

private def c169_out : List Nat :=
[0, 211344597, 422029473, 632054276, 841418658, 1050122271, 1258164770, 1465545812, 1672265058, 1878322169,
  2083716810, 2288448647, 2492517348, 2695922585, 2898664030, 3100741359, 3302154248, 3502902377, 3702985428, 3902403084,
  4101155031, 4299240956, 4496660549, 4693413502, 4889499508, 5084918262, 5279669462, 5473752807, 5667167999, 5859914740,
  6051992735, 6243401691, 6434141315, 6624211318, 6813611411, 7002341308, 7190400723, 7377789373, 7564506975, 7750553249,
  7935927916, 8120630698, 8304661318, 8488019502, 8670704975, 8852717464, 9034056698, 9214722406, 9394714319, 9574032169,
  9752675687, 9930644607, 10107938663, 10284557590, 10460501122, 10635768996, 10810360948, 10984276714, 11157516032, 11330078638,
  11501964270, 11673172665, 11843703561, 12013556697, 12182731812, 12351228647, 12519046942, 12686186439, 12852646880, 13018428010,
  13183529573, 13347951316, 13511692986, 13674754333, 13837135106, 13998835057, 14159853940, 14320191509, 14479847521, 14638821735,
  14797113910, 14954723808, 15111651194, 15267895832, 15423457491, 15578335940, 15732530950, 15886042295, 16038869751, 16191013096,
  16342472110, 16493246574, 16643336274, 16792740995, 16941460526, 17089494659, 17236843186, 17383505903, 17529482607, 17674773099,
  17819377181, 17963294657, 18106525335, 18249069024, 18390925535, 18532094683, 18672576283, 18812370155, 18951476119, 19089893999,
  19227623620, 19364664810, 19501017400, 19636681221, 19771656107, 19905941895, 20039538424, 20172445534, 20304663068, 20436190871,
  20567028789, 20697176671, 20826634367, 20955401729, 21083478611, 21210864869, 21337560360, 21463564944, 21588878480, 21713500831,
  21837431860, 21960671432, 22083219413, 22205075671, 22326240074, 22446712491, 22566492793, 22685580852, 22803976540, 22921679730,
  23038690296, 23155008113, 23270633055, 23385564998, 23499803817, 23613349388, 23726201587, 23838360289, 23949825371, 24060596708,
  24170674175, 24280057647, 24388746997, 24496742099, 24604042826, 24710649049, 24816560638, 24921777462, 25026299388, 25130126282,
  25233258008, 25335694429, 25437435404, 25538480790, 25638830443, 25738484215, 25837441955, 25935703510, 26033268722, 26130137431,
  26226309472, 26321784676, 26416562870, 26510643876, 26604027510, 26696713585, 26788701906, 26879992273, 26970584480, 27060478312,
  27149673549, 27238169962, 27325967314, 27413065359, 27499463840, 27585162492, 27670161036, 27754459183, 27838056630, 27920953088,
  28003148282, 28084641952, 28165433850, 28245523741, 28324911402, 28403596628, 28481579221, 28558858996, 28635435779, 28711309408,
  28786479732, 28860946610, 28934709912, 29007769519, 29080125321, 29151777217, 29222725117, 29292968939, 29362508610, 29431344066,
  29499475251, 29566902117, 29633624623, 29699642736, 29764956430, 29829565687, 29893470494, 29956670844, 30019166738, 30080958182,
  30142045188, 30202427772, 30262105956, 30321079767, 30379349235, 30436914396, 30493775288, 30549931955, 30605384442, 30660132804,
  30714177103, 30767517406, 30820153779, 30872086292, 30923315014, 30973840017, 31023661372, 31072779151, 31121193429, 31168904283,
  31215911786, 31262216013, 31307817036, 31352714925, 31396909750, 31440401578, 31483190474, 31525276500, 31566659715, 31607340176,
  31647317936, 31686593043, 31725165543, 31763035477, 31800202884, 31836667797, 31872430245, 31907490251, 31941847830, 31975502992,
  32008455740, 32040706070, 32072253970, 32103099419, 32133242390, 32162682845, 32191420739, 32219456016, 32246788611, 32273418448,
  32299345442, 32324569495, 32349090498, 32372908330, 32396022855, 32418433927, 32440141383, 32461145048, 32481444731, 32501040225,
  32519931308, 32538117741, 32555599268, 32572375613, 32588446483, 32603811565, 32618470524, 32632423006, 32645668633, 32658207005,
  32670037698, 32681160264, 32691574228, 32701279087, 32710274310, 32718559335, 32726133570, 32732996390, 32739147134, 32744585106,
  32749309571, 32753319756, 32756614843, 32759193970, 32761056228, 32762200655, 32762626238, 32762331904, 32761316519, 32759578883,
  32757117722, 32753931685, 32750019335, 32745379139, 32740009458, 32733908535, 32727074474, 32719505216, 32711202297, 32702167290,
  32692401680, 32681906832, 32670684148, 32658735006, 32646061312, 32632663929, 32618544190, 32603703404, 32588142852, 32571863790,
  32554867448, 32537155030, 32518727714, 32499586616, 32479732861, 32459167548, 32437891748, 32415906506, 32393212841, 32369811706,
  32345704065, 32320890855, 32295372984, 32269151332, 32242226714, 32214599955, 32186271852, 32157243172, 32127514653, 32097087006,
  32065960911, 32034137019, 32001615911, 31968398177, 31934484378, 31899875045, 31864570677, 31828571743, 31791879198, 31754494397,
  31716417614, 31677649178, 31638189296, 31598038141, 31557195944, 31515662809, 31473438805, 31430524528, 31386919972, 31342625095,
  31297639817, 31251964020, 31205597550, 31158540212, 31110791875, 31062352264, 31013221065, 30963397922, 30912882544, 30861674489,
  30809773272, 30757178474, 30703889520, 30649906128, 30595227741, 30539853638, 30483783050, 30427015156, 30369549085, 30311384036,
  30252519031, 30192953035, 30132684959, 30071713654, 30010038047, 29947656868, 29884568785, 29820772402, 29756266460, 29691049535,
  29625119824, 29558475775, 29491115689, 29423037656, 29354239932, 29284720426, 29214477270, 29143508166, 29071810956, 28999383324,
  28926222843, 28852327009, 28777693187, 28702318608, 28626200407, 28549335596, 28471721061, 28393353564, 28314229696, 28234346045,
  28153698890, 28072284346, 27990098350, 27907136654, 27823394807, 27738868150, 27653551794, 27567440609, 27480529205, 27392811978,
  27304282932, 27214935740, 27124763716, 27033759780, 26941916415, 26849225626, 26755678881, 26661267076, 26565980383, 26469808198,
  26372739023, 26274760304, 26175858245, 26076017524, 25975220947, 25873448935, 25770678193, 25667517909, 25564027923, 25460235481,
  25356046162, 25251458163, 25146465395, 25041070283, 24935270968, 24829065570, 24722452188, 24615424515, 24507985002, 24400131689,
  24291862593, 24183175713, 24074064504, 23964522335, 23854556250, 23744173374, 23633353097, 23522088560, 23410396311, 23298269457,
  23185710538, 23072741244, 22959325799, 22845457059, 22731137515, 22616374596, 22501156096, 22385479585, 22269342594, 22152742646,
  22035677222, 21918148875, 21800155057, 21681688014, 21562745090, 21443328873, 21323436674, 21203076413, 21082234709, 20960892574,
  20839057948, 20716727947, 20593993263, 20470679593, 20346867220, 20222553130, 20097734266, 19972407531, 19846569783, 19720217837,
  19593348463, 19465952484, 19338032483, 19209585089, 19080606881, 18951094389, 18821044089, 18690446216, 18559303338, 18427611770,
  18295367783, 18162567565, 18029200789, 17895270011, 17760771262, 17625700483, 17490053561, 17353826316, 17217014501, 17079613794,
  16941612877, 16803014218, 16663813274, 16524005421, 16383585954, 16242550087, 16100980720, 15958946225, 15816265259, 15672947428,
  15528972448, 15384334812, 15239044301, 15093079821, 14946435572, 14799200664, 14651273898, 14502649086, 14353319944, 14203280029,
  14052522776, 13901041501, 13748846493, 13595913582, 13442235638, 13287805336, 13132633222, 12976693606, 12819978689, 12662499170,
  12504228101, 12345214664, 12185411990, 12024791812, 11863345114, 11701062606, 11537934779, 11373972732, 11209145539, 11043442906,
  10876854278, 10709368761, 10540997651, 10371706918, 10201484690, 10030318762, 9858230858, 9685191809, 9511136214, 9336104601,
  9160070476, 8982996704, 8804909120, 8625747541, 8445547366, 8264234173, 8081829136, 7898303434, 7713636214, 7527811534,
  7340805086, 7152591357, 6963151411, 6772461573, 6580497300, 6387234821, 6192641777, 5996714078, 5799396336, 5600656661,
  5400461429, 5198774834, 4995558604, 4790772874, 4584373996, 4376316442, 4166550760, 3955035378, 3741698293, 3526477547,
  3309305933, 3090109725, 2868807997, 2645312048, 2419522992, 2191334877, 1960616131, 1727225193, 1490999192, 1251747520,
  1009246223, 763221493, 513337969, 259168023, 0]

private def c170_out : List Nat :=
[0, 187692492, 374777347, 561254511, 747123932, 932385558, 1117039338, 1301085224, 1484523167, 1667353121,
  1849575040, 2031188879, 2212194595, 2392592146, 2572381490, 2751562588, 2930135400, 3108099889, 3285456018, 3462203751,
  3638343053, 3813873890, 3988796230, 4163110041, 4336815292, 4509911954, 4682399997, 4854279394, 5025550117, 5196212140,
  5366265438, 5535709986, 5704545760, 5872772737, 6040390895, 6207400211, 6373800665, 6539592236, 6704774904, 6869348649,
  7033313452, 7196669295, 7359416159, 7521554027, 7683082881, 7844002704, 8004313479, 8164015189, 8323107817, 8481591346,
  8639465761, 8796731044, 8953387179, 9109434150, 9264871939, 9419700530, 9573919905, 9727530046, 9880530935, 10032922554,
  10184704884, 10335877905, 10486441597, 10636395939, 10785740910, 10934476487, 11082602646, 11230119363, 11377026612, 11523324367,
  11669012599, 11814091279, 11958560377, 12102419861, 12245669697, 12388309849, 12530340280, 12671760951, 12812571821, 12952772847,
  13092363984, 13231345184, 13369716397, 13507477571, 13644628650, 13781169576, 13917100288, 14052420722, 14187130810, 14321230482,
  14454719663, 14587598275, 14719866236, 14851523459, 14982569855, 15113005328, 15242829778, 15372043100, 15500645184, 15628635914,
  15756015168, 15882782818, 16008938730, 16134482762, 16259414765, 16383734582, 16507442047, 16630536985, 16753019232, 16874888632,
  16996145041, 17116788327, 17236818368, 17356235051, 17475038271, 17593227931, 17710803943, 17827766228, 17944114714, 18059849336,
  18174970039, 18289476773, 18403369498, 18516648179, 18629312789, 18741363308, 18852799723, 18963622027, 19073830219, 19183424305,
  19292404297, 19400770213, 19508522076, 19615659918, 19722183775, 19828093688, 19933389704, 20038071874, 20142140256, 20245594911,
  20348435905, 20450663308, 20552277196, 20653277647, 20753664745, 20853438577, 20952599234, 21051146811, 21149081406, 21246403121,
  21343112062, 21439208337, 21534692057, 21629563336, 21723822293, 21817469048, 21910503723, 22002926443, 22094737334, 22185936524,
  22276524145, 22366500329, 22455865210, 22544618924, 22632761608, 22720293400, 22807214439, 22893524866, 22979224822, 23064314450,
  23148793891, 23232663289, 23315922786, 23398572527, 23480612654, 23562043310, 23642864639, 23723076783, 23802679883, 23881674081,
  23960059518, 24037836333, 24115004664, 24191564648, 24267516421, 24342860116, 24417595866, 24491723801, 24565244053, 24638156757,
  24710462044, 24782160044, 24853250883, 24923734684, 24993611566, 25062881646, 25131545035, 25199601845, 25267052183, 25333896152,
  25400133849, 25465765368, 25530790797, 25595210220, 25659023715, 25722231355, 25784833208, 25846829334, 25908219790, 25969004626,
  26029183886, 26088757606, 26147725817, 26206088545, 26263845808, 26320997617, 26377543976, 26433484880, 26488820316, 26543550264,
  26597674694, 26651193568, 26704106838, 26756414447, 26808116329, 26859212408, 26909702597, 26959586798, 27008864905, 27057536800,
  27105602352, 27153061420, 27199913849, 27246159473, 27291798112, 27336829573, 27381253651, 27425070124, 27468278757, 27510879300,
  27552871487, 27594255037, 27635029652, 27675195016, 27714750796, 27753696642, 27792032183, 27829757030, 27866870772, 27903372980,
  27939263202, 27974540963, 28009205765, 28043257085, 28076694374, 28109517058, 28141724533, 28173316168, 28204291300, 28234649236,
  28264389249, 28293510575, 28322012416, 28349893932, 28377154243, 28403792424, 28429807504, 28455198461, 28479964220, 28504103646,
  28527615543, 28550498645, 28572751611, 28594373014, 28615361333, 28635714939, 28655432070, 28674514189, 28692962739, 28710779509,
  28727966435, 28744524888, 28760456220, 28775761738, 28790442758, 28804500575, 28817936466, 28830751689, 28842947459, 28854524997,
  28865485505, 28875830167, 28885560149, 28894676570, 28903180504, 28911073060, 28918355383, 28925028490, 28931093351, 28936551028,
  28941402536, 28945648899, 28949291263, 28952330557, 28954767661, 28956603466, 28957838901, 28958474818, 28958512049, 28957951407,
  28956793685, 28955039658, 28952690111, 28949745808, 28946207464, 28942075775, 28937351446, 28932035164, 28926127658, 28919629573,
  28912541440, 28904863832, 28896597303, 28887742937, 28878300785, 28868271372, 28857655201, 28846452755, 28834664494, 28822290859,
  28809332268, 28795789118, 28781661750, 28766950519, 28751655756, 28735777772, 28719316855, 28702273270, 28684647223, 28666438935,
  28647648603, 28628276401, 28608322480, 28587786930, 28566669854, 28544971332, 28522691419, 28499830146, 28476387519, 28452363519,
  28427758102, 28402571158, 28376802591, 28350452280, 28323520076, 28296005805, 28267909264, 28239230741, 28209970923, 28180129427,
  28149705928, 28118699984, 28087111123, 28054938933, 28022182882, 27988842405, 27954917466, 27920407432, 27885311640, 27849629392,
  27813359956, 27776502567, 27739056425, 27701020795, 27662394803, 27623177540, 27583368058, 27542965477, 27501968771, 27460376875,
  27418188791, 27375403371, 27332019762, 27288036840, 27243453321, 27198267876, 27152479130, 27106085659, 27059086113, 27011478968,
  26963262648, 26914435525, 26864995917, 26814942216, 26764272626, 26712985290, 26661078291, 26608549850, 26555398028, 26501620512,
  26447215241, 26392180011, 26336512412, 26280210201, 26223270792, 26165691825, 26107470514, 26048604216, 25989090132, 25928925358,
  25868106913, 25806631690, 25744496451, 25681697866, 25618232484, 25554096731, 25489286914, 25423799171, 25357629639, 25290774152,
  25223228380, 25154987822, 25086047792, 25016403407, 24946049578, 24874980989, 24803192087, 24730677062, 24657429893, 24583444170,
  24508713158, 24433229765, 24356986507, 24279975469, 24202188259, 24123615955, 24044249063, 23964077371, 23883089894, 23801274754,
  23718619022, 23635108526, 23550727569, 23465458572, 23379281545, 23292172429, 23204675512, 23116789054, 23028572894, 22940054278,
  22851138785, 22761824611, 22672105669, 22581984383, 22491458894, 22400527321, 22309187765, 22217433918, 22125268231, 22032688743,
  21939693473, 21846280418, 21752443034, 21658174691, 21563482431, 21468373381, 21372826930, 21276836219, 21180417795, 21083564767,
  20986279674, 20888584205, 20790442585, 20691847670, 20592801952, 20493312858, 20393368183, 20292965497, 20192102332, 20090776210,
  19988984611, 19886730090, 19784010097, 19680816879, 19577147780, 19473005388, 19368387014, 19263300579, 19157732700, 19051664391,
  18945103590, 18838047414, 18730586555, 18622546711, 18514008164, 18404967899, 18295422861, 18185369951, 18074806028, 17963727907,
  17852132359, 17740010205, 17627364030, 17514190462, 17400486080, 17286247413, 17171470939, 17056146891, 16940277839, 16823860097,
  16706889935, 16589363542, 16471270592, 16352613639, 16233388716, 16113591762, 15993218665, 15872265246, 15750727256, 15628600375,
  15505873284, 15382548451, 15258621333, 15134087306, 15008941665, 14883179623, 14756884081, 14630123412, 14502716271, 14374672266,
  14245971111, 14116607300, 13986590614, 13855899959, 13724529535, 13592568452, 13459915511, 13326564524, 13192509208, 13057743118,
  12922259691, 12786052242, 12649131060, 12511471975, 12373067856, 12233911379, 12094013090, 11953347300, 11811906209, 11669700516,
  11526703272, 11382963661, 11238434813, 11093088461, 10946915588, 10799906905, 10652052904, 10503364682, 10353811315, 10203382508,
  10052067706, 9899856015, 9746758730, 9592741823, 9437793421, 9281901318, 9125087239, 8967322015, 8808540245, 8648782457,
  8488022158, 8326222211, 8163408453, 7999520700, 7834594351, 7668554984, 7501423773, 7333171897, 7163778502, 6993227647,
  6821495024, 6648555120, 6474388999, 6298972986, 6122282539, 5944293886, 5764974667, 5584320793, 5402276876, 5218811027,
  5033889620, 4847476851, 4659534446, 4470022541, 4278897488, 4086113759, 3891621903, 3695380347, 3497317087, 3297370167,
  3095472379, 2891549997, 2685522095, 2477299972, 2266784741, 2053870451, 1838425531, 1620308418, 1399356242, 1175378395,
  948150923, 717400018, 482790319, 243894198, 0]

private def c171_out : List Nat :=
[0, 184430884, 368264446, 551500680, 734139582, 916181148, 1097625375, 1278472262, 1458721807, 1638374009,
  1817428868, 1995886386, 2173746564, 2351009404, 2527674909, 2703743082, 2879213928, 3054087451, 3228363658, 3402042554,
  3575124146, 3747608442, 3919495449, 4090785176, 4261477632, 4431572826, 4601070768, 4769971469, 4938274940, 5105981191,
  5273090234, 5439602081, 5605516744, 5770834236, 5935554569, 6099677756, 6263203810, 6426132743, 6588464569, 6750199301,
  6911336952, 7071877536, 7231821065, 7391167552, 7549917010, 7708069451, 7865624888, 8022583333, 8178944797, 8334709291,
  8489876826, 8644447413, 8798421061, 8951797779, 9104577576, 9256760459, 9408346435, 9559335510, 9709727689, 9859522977,
  10008721376, 10157322889, 10305327516, 10452735257, 10599546110, 10745760073, 10891377140, 11036397306, 11180820563, 11324646901,
  11467876309, 11610508774, 11752544281, 11893982812, 12034824349, 12175068869, 12314716349, 12453766762, 12592220079, 12730076269,
  12867335297, 13003997125, 13140061712, 13275529015, 13410398987, 13544671576, 13678346729, 13811424387, 13943904488, 14075786965,
  14207071748, 14337758761, 14467847924, 14597339152, 14726232354, 14854527435, 14982224292, 15109322818, 15235822899, 15361724413,
  15487027232, 15611731220, 15735836233, 15859342119, 15982248715, 16104555868, 16226263434, 16347371278, 16467879275, 16587787313,
  16707095287, 16825803101, 16943910666, 17061417902, 17178324735, 17294631100, 17410336939, 17525442200, 17639946839, 17753850819,
  17867154109, 17979856686, 18091958532, 18203459635, 18314359990, 18424659598, 18534358465, 18643456603, 18751954030, 18859850769,
  18967146848, 19073842302, 19179937171, 19285431499, 19390325335, 19494618732, 19598311748, 19701404446, 19803896891, 19905789154,
  20007081308, 20107773432, 20207865606, 20307357916, 20406250449, 20504543297, 20602236555, 20699330320, 20795824693, 20891719777,
  20987015678, 21081712503, 21175810366, 21269309379, 21362209657, 21454511316, 21546214475, 21637319254, 21727825775, 21817734161,
  21907044537, 21995757028, 22083871761, 22171388863, 22258308463, 22344630690, 22430355673, 22515483542, 22600014427, 22683948458,
  22767285765, 22850026479, 22932170729, 23013718643, 23094670351, 23175025980, 23254785658, 23333949511, 23412517663, 23490490239,
  23567867361, 23644649149, 23720835723, 23796427199, 23871423694, 23945825320, 24019632192, 24092844427, 24165462138, 24237485437,
  24308914432, 24379749227, 24449989923, 24519636618, 24588689404, 24657148373, 24725013613, 24792285206, 24858963232, 24925047763,
  24990538868, 25055436609, 25119741045, 25183452229, 25246570207, 25309095020, 25371026703, 25432365284, 25493110786, 25553263226,
  25612822612, 25671788948, 25730162231, 25787942451, 25845129590, 25901723621, 25957724509, 26013132212, 26067946679, 26122167849,
  26175795652, 26228830009, 26281270831, 26333118020, 26384371467, 26435031053, 26485096648, 26534568112, 26583445292, 26631728024,
  26679416132, 26726509426, 26773007704, 26818910751, 26864218339, 26908930225, 26953046151, 26996565845, 27039489019, 27081815369,
  27123544576, 27164676302, 27205210192, 27245145874, 27284482955, 27323221025, 27361359652, 27398898385, 27435836750, 27472174252,
  27507910372, 27543044566, 27577576265, 27611504874, 27644829769, 27677550299, 27709665782, 27741175505, 27772078721, 27802374649,
  27832062470, 27861141328, 27889610324, 27917468516, 27944714916, 27971348485, 27997368132, 28022772707, 28047560999, 28071731727,
  28095283536, 28118214988, 28140524550, 28162210582, 28183271313, 28203708142, 28223522450, 28242715600, 28261289295, 28279245390,
  28296585175, 28313309924, 28329420865, 28344919236, 28359806254, 28374083121, 28387751018, 28400811084, 28413264465, 28425112290,
  28436355667, 28446995689, 28457033402, 28466469809, 28475305947, 28483542889, 28491181581, 28498222923, 28504667908, 28510517481,
  28515772598, 28520434335, 28524503553, 28527981067, 28530867700, 28533164315, 28534871698, 28535990617, 28536521820, 28536466036,
  28535823977, 28534596363, 28532783897, 28530387231, 28527406999, 28523843846, 28519698397, 28514971321, 28509663203, 28503774514,
  28497305770, 28490257466, 28482630624, 28474425242, 28465641787, 28456280705, 28446342423, 28435827345, 28424735857, 28413068322,
  28400825083, 28388006428, 28374612656, 28360644047, 28346100858, 28330983325, 28315291662, 28299026024, 28282186580, 28264773477,
  28246786840, 28228226769, 28209093305, 28189386503, 28169106394, 28148252986, 28126826262, 28104826181, 28082252677, 28059105660,
  28035384974, 28011090478, 27986222005, 27960779363, 27934762333, 27908170670, 27881004613, 27853264802, 27824950812, 27796062276,
  27766598711, 27736559604, 27705944503, 27674752836, 27642983998, 27610637911, 27577713905, 27544211277, 27510129292, 27475467182,
  27440224144, 27404399341, 27367992001, 27331001216, 27293426041, 27255265494, 27216518660, 27177184479, 27137261852, 27096749749,
  27055646988, 27013952682, 26971665675, 26928784652, 26885308254, 26841235074, 26796563659, 26751292629, 26705420431, 26658945462,
  26611866065, 26564180529, 26515887221, 26466984317, 26417469934, 26367342130, 26316599100, 26265238879, 26213259133, 26160657776,
  26107432581, 26053581116, 25999101115, 25943989973, 25888245308, 25831864315, 25774844330, 25717182537, 25658876013, 25599921760,
  25540316655, 25480057443, 25419140780, 25357563200, 25295321116, 25232410822, 25168828444, 25104570108, 25039631638, 24974008696,
  24907696773, 24840691176, 24772987016, 24704579201, 24635462412, 24565631095, 24495079439, 24423801425, 24351790647, 24279040375,
  24205543525, 24131292623, 24056279766, 23980496577, 23903934152, 23826583018, 23748432989, 23669473109, 23589691535, 23509075379,
  23427610517, 23345281308, 23262070240, 23177957403, 23092918843, 23007494213, 22921681782, 22835479810, 22748948136, 22662114006,
  22574882999, 22487253312, 22399218856, 22310782056, 22221941053, 22132693967, 22043038897, 21952969536, 21862488335, 21771593334,
  21680282550, 21588553982, 21496401084, 21403817227, 21310809454, 21217384890, 21123522925, 21029216700, 20934482763, 20839314221,
  20743713614, 20647702632, 20551245499, 20454335071, 20356973839, 20259169232, 20160909044, 20062190845, 19963012166, 19863370530,
  19763263417, 19662693382, 19561657876, 19460149145, 19358164533, 19255706628, 19152772741, 19049370792, 18945487400, 18841103577,
  18736227263, 18630855574, 18525079202, 18418723844, 18311869783, 18204514005, 18096653453, 17988285030, 17879405594, 17770011960,
  17660100898, 17549663231, 17438701542, 17327212460, 17215192564, 17102638384, 16989546396, 16875906835, 16761722269, 16646989013,
  16531703338, 16415861432, 16299452968, 16182480502, 16064940065, 15946827598, 15828138988, 15708870055, 15589016552, 15468574157,
  15347531552, 15225891205, 15103648573, 14980799032, 14857337877, 14733260322, 14608649267, 14483573084, 14357850430, 14231490911,
  14104474243, 13976794919, 13848462720, 13719456552, 13589770615, 13459494019, 13328525564, 13196859064, 13064488234, 12931406631,
  12797607690, 12663084727, 12527848031, 12391873432, 12255153800, 12117681810, 11979468008, 11840486704, 11700730099, 11560208892,
  11418896135, 11276841010, 11133996648, 10990334782, 10845846396, 10700522200, 10554352685, 10407348949, 10259480068, 10110735747,
  9961105431, 9810578226, 9659165428, 9506833007, 9353569091, 9199361475, 9044231883, 8888151146, 8731053863, 8572980562,
  8413904749, 8253789289, 8092660017, 7930456750, 7767214887, 7602860006, 7437413281, 7270845891, 7103136983, 6934270615,
  6764222479, 6592967062, 6420485428, 6246753902, 6071747941, 5895443774, 5717809042, 5538839655, 5358480225, 5176698862,
  4993461942, 4808733659, 4622475741, 4434648323, 4245207757, 4054108515, 3861301145, 3666744075, 3470365302, 3272102868,
  3071889566, 2869651670, 2665308254, 2458770617, 2249939873, 2038710070, 1824949636, 1608517010, 1389249321, 1166955961,
  941412976, 712346557, 479421345, 242209711, 0]

private def c172_m0 : List Nat :=
[0, 182772578, 364953162, 546541766, 727538404, 907943092, 1087755846, 1266976682, 1445605617, 1623642669,
  1801087856, 1977941196, 2154202709, 2329872414, 2504950332, 2679436483, 2853330888, 3026633569, 3199344548, 3371463847,
  3542991489, 3713927498, 3884271897, 4054024709, 4223185959, 4391755672, 4559733872, 4727120584, 4893915833, 5060119644,
  5225732042, 5390753053, 5555182702, 5719021014, 5882268015, 6044923731, 6206988186, 6368461405, 6529343414, 6689634237,
  6849333898, 7008442421, 7166959831, 7324886150, 7482221402, 7638965608, 7795118791, 7950680972, 8105652172, 8260032411,
  8413821708, 8567020081, 8719627548, 8871644126, 9023069831, 9173904677, 9324148677, 9473801845, 9622864191, 9771335725,
  9919216456, 10066506391, 10213205536, 10359313895, 10504831470, 10649758262, 10794094269, 10937839489, 11080993916, 11223557544,
  11365530363, 11506912362, 11647703526, 11787903840, 11927513284, 12066531837, 12204959474, 12342796168, 12480041889, 12616696603,
  12752760273, 12888232859, 13023114317, 13157404599, 13291103654, 13424211426, 13556727855, 13688652878, 13819986425, 13950728422,
  14080878791, 14210437448, 14339404303, 14467779260, 14595562218, 14722753069, 14849351698, 14975357983, 15100771794, 15225592993,
  15349821434, 15473456960, 15596499425, 15718948690, 15840804625, 15962067109, 16082736030, 16202811289, 16322292793, 16441180458,
  16559474206, 16677173968, 16794279681, 16910791290, 17026708746, 17142032007, 17256761038, 17370895810, 17484436300, 17597382493,
  17709734378, 17821491950, 17932655211, 18043224168, 18153198833, 18262579224, 18371365364, 18479557280, 18587155005, 18694158579,
  18800568044, 18906383449, 19011604845, 19116232289, 19220265841, 19323705566, 19426551532, 19528803811, 19630462478, 19731527611,
  19831999293, 19931877610, 20031162650, 20129854504, 20227953266, 20325459034, 20422371907, 20518691988, 20614419381, 20709554192,
  20804096533, 20898046514, 20991404248, 21084169849, 21176343433, 21267925117, 21358915020, 21449313262, 21539119964, 21628335247,
  21716959235, 21804992051, 21892433819, 21979284664, 22065544710, 22151214083, 22236292907, 22320781308, 22404679410, 22487987338,
  22570705216, 22652833167, 22734371314, 22815319778, 22895678680, 22975448141, 23054628278, 23133219209, 23211221050, 23288633914,
  23365457913, 23441693158, 23517339756, 23592397814, 23666867438, 23740748737, 23814041818, 23886746784, 23958863735, 24030392767,
  24101333973, 24171687442, 24241453258, 24310631505, 24379222263, 24447225605, 24514641602, 24581470318, 24647711812, 24713366139,
  24778433348, 24842913483, 24906806582, 24970112676, 25032831792, 25094963949, 25156509161, 25217467434, 25277838769, 25337623160,
  25396820595, 25455431055, 25513454512, 25570890931, 25627740267, 25684002469, 25739677476, 25794765218, 25849265617, 25903178584,
  25956504022, 26009241823, 26061391869, 26112954031, 26163928171, 26214314140, 26264111776, 26313320906, 26361941345, 26409972894,
  26457415343, 26504268468, 26550532033, 26596205785, 26641289459, 26685782774, 26729685434, 26772997128, 26815717527, 26857846286,
  26899383043, 26940327417, 26980679009, 27020437400, 27059602152, 27098172806, 27136148882, 27173529878, 27210315268, 27246504502,
  27282097004, 27317092174, 27351489383, 27385287974, 27418487259, 27451086520, 27483085007, 27514481934, 27545276478, 27575467779,
  27605054935, 27634037002, 27662412988, 27690181854, 27717342507, 27743893796, 27769834509, 27795163367, 27819879016, 27843980020,
  27867464849, 27890331867, 27912579308, 27934208541, 27955220915, 27975617762, 27995400395, 28014570469, 28033129787, 28051079592,
  28068421110, 28085155524, 28101284025, 28116807786, 28131727961, 28146045688, 28159762060, 28172878180, 28185395131, 28197313980,
  28208635775, 28219361520, 28229492175, 28239028735, 28247972231, 28256323568, 28264083606, 28271253296, 28277833544, 28283825264,
  28289229492, 28294047051, 28298278715, 28301925270, 28304987540, 28307466273, 28309362199, 28310676029, 28311408456, 28311560154,
  28311131808, 28310124084, 28308537599, 28306372951, 28303630750, 28300311586, 28296416093, 28291944822, 28286898211, 28281276742,
  28275080877, 28268311603, 28260968888, 28253053166, 28244564851, 28235504338, 28225872000, 28215668191, 28204893245, 28193547473,
  28181631133, 28169144495, 28156087809, 28142461302, 28128265182, 28113499633, 28098164782, 28082260771, 28065787719, 28048745722,
  28031134854, 28012955129, 27994206574, 27974889195, 27955002973, 27934547866, 27913523807, 27891930706, 27869768447, 27847036849,
  27823735748, 27799864953, 27775424247, 27750413388, 27724832107, 27698680619, 27671959535, 27644668407, 27616806847, 27588374352,
  27559370387, 27529794480, 27499646037, 27468924435, 27437629572, 27405760759, 27373317274, 27340298363, 27306703240, 27272531084,
  27237781040, 27202452318, 27166543993, 27130055103, 27092984649, 27055331700, 27017095180, 26978273974, 26938867036, 26898873170,
  26858291472, 26817120771, 26775359738, 26733007000, 26690061138, 26646520686, 26602384250, 26557650266, 26512317118, 26466383138,
  26419846605, 26372705874, 26324959111, 26276604423, 26227639858, 26178063602, 26127873681, 26077067753, 26025643725, 25973599361,
  25920932224, 25867640041, 25813720201, 25759170315, 25703987575, 25648169313, 25591712708, 25534614834, 25476872691, 25418483153,
  25359442965, 25299748781, 25239397137, 25178384445, 25116707001, 25054360934, 24991342372, 24927647143, 24863270914, 24798209181,
  24732457260, 24666010270, 24598863127, 24531010523, 24462446916, 24393166509, 24323163296, 24252430889, 24180962576, 24108751292,
  24035789587, 23962069582, 23887582929, 23812320753, 23736273615, 23659431365, 23581783090, 23503316994, 23424020240, 23343878765,
  23262876994, 23180997495, 23098220449, 23014522016, 22930439218, 22845970351, 22761113683, 22675867474, 22590291563, 22504413196,
  22418137951, 22331464026, 22244385333, 22156904296, 22069019056, 21980727732, 21892028425, 21802914827, 21713389389, 21623450150,
  21533095128, 21442322322, 21351125187, 21259497093, 21167445082, 21074976281, 20982070079, 20888719617, 20794941442, 20700728663,
  20606083819, 20511028599, 20415527228, 20319572562, 20223167093, 20126318248, 20029013822, 19931251385, 19833028469, 19734342596,
  19635191246, 19535576974, 19435497230, 19334944261, 19233915411, 19132413268, 19030435143, 18927988957, 18825061327, 18721633267,
  18617712715, 18513296788, 18408476178, 18303076582, 18197178284, 18090778268, 17983873479, 17876460818, 17768537144, 17660099272,
  17551143973, 17441662068, 17331656142, 17221122823, 17110058690, 16998460272, 16886324047, 16773640248, 16660411445, 16546633952,
  16432304039, 16317417895, 16201965194, 16085948490, 15969363816, 15852207111, 15734474263, 15616161093, 15497263352, 15377776720,
  15257689878, 15137005294, 15015718425, 14893824647, 14771319255, 14648197462, 14524542169, 14400421749, 14275654857, 14150251101,
  14024190195, 13897466633, 13770090196, 13642039790, 13513309615, 13383988781, 13253976089, 13123265351, 12991850284, 12859724443,
  12726881265, 12593314065, 12459033132, 12324014296, 12188250426, 12051734198, 11914476158, 11776450617, 11637649775, 11498084331,
  11357727336, 11216627974, 11074739375, 10932033272, 10788500648, 10644132214, 10498918462, 10352870489, 10205957371, 10058168813,
  9909494260, 9759922818, 9609465782, 9458089124, 9305780971, 9152529117, 8998355287, 8843230312, 8687088791, 8529971252,
  8371851202, 8212691504, 8052517995, 7891270491, 7728984391, 7565585273, 7401094311, 7235482684, 7068729538, 6900818932,
  6731726558, 6561426903, 6389901031, 6217125267, 6043075069, 5867726665, 5691047695, 5513034070, 5333630402, 5152804802,
  4970523644, 4786751124, 4601448968, 4414577312, 4226092508, 4035949028, 3844097421, 3650496114, 3455073103, 3257766432,
  3058508893, 2857226760, 2653839107, 2448257233, 2240382251, 2030108210, 1817303539, 1601826675, 1383514748, 1162177150,
  937589927, 709479271, 477509821, 241253949, 0]

private def c172_out : List Nat :=
[0, 182766620, 364941265, 546523949, 727514686, 907913492, 1087720383, 1266935376, 1445558487, 1623589734,
  1801029136, 1977876711, 2154132478, 2329796458, 2504868670, 2679349135, 2853237874, 3026534910, 3199240264, 3371353959,
  3542876017, 3713806462, 3884145318, 4053892608, 4223048357, 4391612590, 4559585331, 4726966605, 4893756437, 5059954852,
  5225561876, 5390577534, 5555001852, 5718834855, 5882076569, 6044727019, 6206786230, 6368254228, 6529131037, 6689416682,
  6849111188, 7008214578, 7166726877, 7324648108, 7481978294, 7638717457, 7794865620, 7950422804, 8105389029, 8259764316,
  8413548684, 8566742151, 8719344735, 8871356453, 9022777321, 9173607353, 9323846563, 9473494964, 9622552567, 9771019382,
  9918895417, 10066180680, 10212875176, 10358978909, 10504491882, 10649414096, 10793745550, 10937486240, 11080636162, 11223195308,
  11365163670, 11506541236, 11647327991, 11787523920, 11927129004, 12066143221, 12204566547, 12342398954, 12479640412, 12616290888,
  12752350344, 12887818741, 13022696035, 13156982178, 13290677118, 13423780800, 13556293165, 13688214148, 13819543680, 13950281688,
  14080428092, 14209982809, 14338945749, 14467316817, 14595095911, 14722282923, 14848877738, 14974880234, 15100290282, 15225107743,
  15349332471, 15472964310, 15596003113, 15718448742, 15840301066, 15961559965, 16082225327, 16202297052, 16321775048, 16440659230,
  16558949521, 16676645852, 16793748159, 16910256388, 17026170489, 17141490421, 17256216149, 17370347644, 17483884883, 17596827850,
  17709176535, 17820930933, 17932091046, 18042656881, 18152628450, 18262005770, 18370788865, 18478977762, 18586572494, 18693573100,
  18799979624, 18905792113, 19011010619, 19115635199, 19219665913, 19323102826, 19425946005, 19528195523, 19629851455, 19730913879,
  19831382878, 19931258537, 20030540945, 20129230193, 20227326375, 20324829588, 20421739933, 20518057511, 20613782427, 20708914787,
  20803454702, 20897402283, 20990757642, 21083520894, 21175692154, 21267271540, 21358259170, 21448655165, 21538459645, 21627672732,
  21716294549, 21804325220, 21891764868, 21978613619, 22064871596, 22150538925, 22235615731, 22320102139, 22403998274, 22487304260,
  22570020221, 22652146280, 22733682560, 22814629183, 22894986269, 22974753939, 23053932310, 23132521500, 23210521625, 23287932798,
  23364755131, 23440988734, 23516633716, 23591690182, 23666158239, 23740037996, 23813329560, 23886033033, 23958148516, 24029676105,
  24100615892, 24170967967, 24240732414, 24309909316, 24378498753, 24446500799, 24513915524, 24580742992, 24646983263, 24712636391,
  24777702425, 24842181409, 24906073381, 24969378372, 25032096409, 25094227511, 25155771692, 25216728958, 25277099310, 25336882742,
  25396079242, 25454688790, 25512711359, 25570146913, 25626995408, 25683256792, 25738931005, 25794017977, 25848517629, 25902429873,
  25955754610, 26008491734, 26060641126, 26112202658, 26163176191, 26213561575, 26263358649, 26312567240, 26361187163, 26409218219,
  26456660199, 26503512877, 26549776017, 26595449368, 26640532663, 26685025622, 26728927949, 26772239331, 26814959441, 26857087934,
  26898624447, 26939568599, 26979919991, 27019678204, 27058842800, 27097413320, 27135389285, 27172770191, 27209555513, 27245744701,
  27281337180, 27316332348, 27350729577, 27384528209, 27417727557, 27450326903, 27482325496, 27513722550, 27544517243, 27574708714,
  27604296062, 27633278342, 27661654562, 27689423683, 27716584612, 27743136198, 27769077230, 27794406427, 27819122436, 27843223820,
  27866709050, 27889576490, 27911824374, 27933454070, 27954466928, 27974864279, 27994647437, 28013818055, 28032377937, 28050328326,
  28067670448, 28084405486, 28100534630, 28116059053, 28130979909, 28145298336, 28159015428, 28172132286, 28184649994, 28196569618,
  28207892207, 28218618765, 28228750251, 28238287661, 28247232025, 28255584248, 28263345190, 28270515802, 28277096989, 28283089666,
  28288494869, 28293313419, 28297546092, 28301193673, 28304256986, 28306736779, 28308633782, 28309948706, 28310682244, 28310835069,
  28310407867, 28309401303, 28307815995, 28305652540, 28302911548, 28299593610, 28295699358, 28291229344, 28286184006, 28280563826,
  28274369266, 28267601312, 28260259932, 28252345560, 28243858611, 28234799479, 28225168537, 28214966140, 28204192620, 28192848289,
  28180933404, 28168448236, 28155393034, 28141768026, 28127573419, 28112809398, 28097476089, 28081573634, 28065102152, 28048061739,
  28030452469, 28012274355, 27993527426, 27974211686, 27954327117, 27933873676, 27912851297, 27891259889, 27869099336, 27846369458,
  27823070089, 27799201039, 27774762092, 27749753004, 27724173507, 27698023816, 27671304541, 27644015235, 27616155510, 27587724862,
  27558722757, 27529148721, 27499002162, 27468282456, 27436989501, 27405122608, 27372681055, 27339664088, 27306070920, 27271900731,
  27237152666, 27201825935, 27165919612, 27129432736, 27092364307, 27054713394, 27016478921, 26977659774, 26938254906, 26898263121,
  26857683515, 26816514916, 26774755997, 26732405384, 26689461657, 26645923351, 26601789072, 26557057255, 26511726285, 26465794493,
  26419260159, 26372121637, 26324377093, 26276024634, 26227062309, 26177488302, 26127300640, 26076496981, 26025075232, 25973033158,
  25920368320, 25867078445, 25813160923, 25758613365, 25703432963, 25647617048, 25591162799, 25534067291, 25476327523, 25417940370,
  25358902576, 25299210795, 25238861563, 25177851292, 25116176278, 25053832650, 24990816536, 24927123763, 24862749999, 24797690741,
  24731941303, 24665496805, 24598352162, 24530502067, 24461940977, 24392663096, 24322662418, 24251932554, 24180466791, 24108258067,
  24035298929, 23961581500, 23887097430, 23811837845, 23735793306, 23658953664, 23581308005, 23502844532, 23423550410, 23343411574,
  23262412450, 23180535605, 23097761221, 23014065458, 22929985330, 22845519133, 22760665135, 22675421596, 22589848355, 22503972658,
  22417700083, 22331028828, 22243952805, 22156474438, 22068591868, 21980303214, 21891606577, 21802495648, 21712972879, 21623036310,
  21532683958, 21441913822, 21350719357, 21259093933, 21167044592, 21074578461, 20981674929, 20888327137, 20794551632, 20700341523,
  20605699348, 20510646798, 20415148097, 20319196101, 20222793302, 20125947127, 20028645371, 19930885604, 19832665358, 19733982155,
  19634833475, 19535221872, 19435144798, 19334594499, 19233568319, 19132068846, 19030093391, 18927649875, 18824724915, 18721299525,
  18617381643, 18512968386, 18408150446, 18302753520, 18196857892, 18090460546, 17983558427, 17876148436, 17768227432, 17659792230,
  17550839601, 17441360366, 17331357110, 17220826461, 17109764998, 16998169250, 16886035695, 16773354566, 16660128432, 16546353609,
  16432026366, 16317142892, 16201692860, 16085678826, 15969096822, 15851942787, 15734212609, 15615902109, 15497007038, 15377523076,
  15257438904, 15136756990, 15015472791, 14893581683, 14771078961, 14647959838, 14524307215, 14400189465, 14275425243, 14150024157,
  14023965921, 13897245029, 13769871262, 13641823526, 13513096021, 13383777857, 13253767835, 13123059767, 12991647370, 12859524199,
  12726683691, 12593119160, 12458840897, 12323824731, 12188063531, 12051549973, 11914294603, 11776271732, 11637473560, 11497910786,
  11357556461, 11216459769, 11074573840, 10931870407, 10788340453, 10643974689, 10498763607, 10352718304, 10205807856, 10058021968,
  9909350085, 9759781312, 9609326946, 9457952958, 9305647474, 9152398290, 8998227130, 8843104825, 8686965974, 8529851105,
  8371733725, 8212576697, 8052405858, 7891161023, 7728877592, 7565481144, 7400992851, 7235383894, 7068633418, 6900725482,
  6731635778, 6561338793, 6389815591, 6217042497, 6042994969, 5867649235, 5690972935, 5512961980, 5333560982, 5152738052,
  4970459564, 4786689714, 4601390228, 4414521242, 4226039108, 4035898298, 3844049361, 3650450724, 3455030383, 3257726382,
  3058471513, 2857192050, 2653807067, 2448227863, 2240355551, 2030084180, 1817282179, 1601807985, 1383498728, 1162163800,
  937579247, 709471261, 477504481, 241251279, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 614 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 484 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103134726 103934220 1000000 tailC_130_1024 484 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 335912978376 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    335912978376 * 799494 ^ 120 ≤ 1 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 614, (runPrimalTours 614 130 1024 120 (gsInitList180 614)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 614) (b := 130) (epsP := 1024) (s_sub_b := 484) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103134726) (bp := 103934220) (p := 799494) (q := 1000000)
    (D := 1000000000) (A := 335912978376) (B := 1) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 614 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 445) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 614 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 444) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 614 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 443) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 614 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 442) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 614 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 442) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 614 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 614 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 614 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 614 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 614 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 614 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 614 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 614 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 182765556 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 614 W14_D_FIN W14_EPS_172 (runCone 614 w14OuterCone c172_out) = 182765556 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 182765556 D24 (2320272 * 2320272) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 614 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 614 614 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 614 614 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 614, (gsSchedUQ24_180 614 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 614 w14OuterStages = (runPrimalTours 614 172 W14_EPS_172 18 (runPrimalTours 614 171 W14_EPS_172 4 (runPrimalTours 614 170 W14_EPS_172 6 (runPrimalTours 614 169 W14_EPS_172 1 (runPrimalTours 614 130 W14_EPS_PRE 120 (gsInitList180 614)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 614 w14OuterStages = (runPrimalTours 614 172 44000 18 (runPrimalTours 614 171 44000 4 (runPrimalTours 614 170 44000 6 (runPrimalTours 614 169 44000 1 (runPrimalTours 614 130 1024 120 (gsInitList180 614)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 614, (runPrimalTours 614 169 44000 1 (runPrimalTours 614 130 1024 120 (gsInitList180 614))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 614, (runPrimalTours 614 170 44000 6 (runPrimalTours 614 169 44000 1 (runPrimalTours 614 130 1024 120 (gsInitList180 614)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 614, (runPrimalTours 614 171 44000 4 (runPrimalTours 614 170 44000 6 (runPrimalTours 614 169 44000 1 (runPrimalTours 614 130 1024 120 (gsInitList180 614))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 614 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 614) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 614) (le_refl 614)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 614) (le_refl 614)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 182765556 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 614 W14_D_FIN W14_EPS_172
            (runCone 614 w14OuterCone (gsSchedUQ24_180 614 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 614 W14_D_FIN W14_EPS_172 (runCone 614 w14OuterCone c172_out) := hmono_n
      _ = 182765556 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((182765556 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2320272 * 2320272 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
