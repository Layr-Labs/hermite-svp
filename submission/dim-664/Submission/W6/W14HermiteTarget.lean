import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 664` Hermite Multiplier (`gamma = 3596574 / 10000 = 359.657400`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x6 -> 171x4 -> 172x15` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `197472704` (`gamma_exact = 359.654982 <= 359.657400`).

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
def W14_GAMMA_NUM : Nat := 3596574
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 6 W14_EPS_172
  , .primal 171 4 W14_EPS_172
  , .primal 172 15 W14_EPS_172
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
[0, 1674663744, 3344275712, 5008835904, 6668344320, 8322800960, 9972205824, 11616558912, 13255860224, 14890109760,
  16519307520, 18143453504, 19762547712, 21376590144, 22985580800, 24589519680, 26188406784, 27782242112, 29371025664, 30954757440,
  32533437440, 34107065664, 35675642112, 37239166784, 38797639680, 40351060800, 41899430144, 43442747712, 44981013504, 46514227520,
  48042389760, 49565500224, 51083558912, 52596565824, 54104520960, 55607424320, 57105275904, 58598075712, 60085823744, 61568520000,
  63046164480, 64518757184, 65986298112, 67448787264, 68906224640, 70358610240, 71805944064, 73248226112, 74685456384, 76117634880,
  77544761600, 78966836544, 80383859712, 81795831104, 83202750720, 84604618560, 86001434624, 87393198912, 88779911424, 90161572160,
  91538181120, 92909738304, 94276243712, 95637697344, 96994099200, 98345449280, 99691747584, 101032994112, 102369188864, 103700331840,
  105026423040, 106347462464, 107663450112, 108974385984, 110280270080, 111581102400, 112876882944, 114167611712, 115453288704, 116733913920,
  118009487360, 119280009024, 120545478912, 121805897024, 123061263360, 124311577920, 125556840704, 126797051712, 128032210944, 129262318400,
  130487374080, 131707377984, 132922330112, 134132230464, 135337079040, 136536875840, 137731620864, 138921314112, 140105955584, 141285545280,
  142460083200, 143629569344, 144794003712, 145953386304, 147107717120, 148256996160, 149401223424, 150540398912, 151674522624, 152803594560,
  153927614720, 155046583104, 156160499712, 157269364544, 158373177600, 159471938880, 160565648384, 161654306112, 162737912064, 163816466240,
  164889968640, 165958419264, 167021818112, 168080165184, 169133460480, 170181704000, 171224895744, 172263035712, 173296123904, 174324160320,
  175347144960, 176365077824, 177377958912, 178385788224, 179388565760, 180386291520, 181378965504, 182366587712, 183349158144, 184326676800,
  185299143680, 186266558784, 187228922112, 188186233664, 189138493440, 190085701440, 191027857664, 191964962112, 192897014784, 193824015680,
  194745964800, 195662862144, 196574707712, 197481501504, 198383243520, 199279933760, 200171572224, 201058158912, 201939693824, 202816176960,
  203687608320, 204553987904, 205415315712, 206271591744, 207122816000, 207968988480, 208810109184, 209646178112, 210477195264, 211303160640,
  212124074240, 212939936064, 213750746112, 214556504384, 215357210880, 216152865600, 216943468544, 217729019712, 218509519104, 219284966720,
  220055362560, 220820706624, 221580998912, 222336239424, 223086428160, 223831565120, 224571650304, 225306683712, 226036665344, 226761595200,
  227481473280, 228196299584, 228906074112, 229610796864, 230310467840, 231005087040, 231694654464, 232379170112, 233058633984, 233733046080,
  234402406400, 235066714944, 235725971712, 236380176704, 237029329920, 237673431360, 238312481024, 238946478912, 239575425024, 240199319360,
  240818161920, 241431952704, 242040691712, 242644378944, 243243014400, 243836598080, 244425129984, 245008610112, 245587038464, 246160415040,
  246728739840, 247292012864, 247850234112, 248403403584, 248951521280, 249494587200, 250032601344, 250565563712, 251093474304, 251616333120,
  252134140160, 252646895424, 253154598912, 253657250624, 254154850560, 254647398720, 255134895104, 255617339712, 256094732544, 256567073600,
  257034362880, 257496600384, 257953786112, 258405920064, 258853002240, 259295032640, 259732011264, 260163938112, 260590813184, 261012636480,
  261429408000, 261841127744, 262247795712, 262649411904, 263045976320, 263437488960, 263823949824, 264205358912, 264581716224, 264953021760,
  265319275520, 265680477504, 266036627712, 266387726144, 266733772800, 267074767680, 267410710784, 267741602112, 268067441664, 268388229440,
  268703965440, 269014649664, 269320282112, 269620862784, 269916391680, 270206868800, 270492294144, 270772667712, 271047989504, 271318259520,
  271583477760, 271843644224, 272098758912, 272348821824, 272593832960, 272833792320, 273068699904, 273298555712, 273523359744, 273743112000,
  273957812480, 274167461184, 274372058112, 274571603264, 274766096640, 274955538240, 275139928064, 275319266112, 275493552384, 275662786880,
  275826969600, 275986100544, 276140179712, 276289207104, 276433182720, 276572106560, 276705978624, 276834798912, 276958567424, 277077284160,
  277190949120, 277299562304, 277403123712, 277501633344, 277595091200, 277683497280, 277766851584, 277845154112, 277918404864, 277986603840,
  278049751040, 278107846464, 278160890112, 278208881984, 278251822080, 278289710400, 278322546944, 278350331712, 278373064704, 278390745920,
  278403375360, 278410953024, 278413478912, 278410953024, 278403375360, 278390745920, 278373064704, 278350331712, 278322546944, 278289710400,
  278251822080, 278208881984, 278160890112, 278107846464, 278049751040, 277986603840, 277918404864, 277845154112, 277766851584, 277683497280,
  277595091200, 277501633344, 277403123712, 277299562304, 277190949120, 277077284160, 276958567424, 276834798912, 276705978624, 276572106560,
  276433182720, 276289207104, 276140179712, 275986100544, 275826969600, 275662786880, 275493552384, 275319266112, 275139928064, 274955538240,
  274766096640, 274571603264, 274372058112, 274167461184, 273957812480, 273743112000, 273523359744, 273298555712, 273068699904, 272833792320,
  272593832960, 272348821824, 272098758912, 271843644224, 271583477760, 271318259520, 271047989504, 270772667712, 270492294144, 270206868800,
  269916391680, 269620862784, 269320282112, 269014649664, 268703965440, 268388229440, 268067441664, 267741602112, 267410710784, 267074767680,
  266733772800, 266387726144, 266036627712, 265680477504, 265319275520, 264953021760, 264581716224, 264205358912, 263823949824, 263437488960,
  263045976320, 262649411904, 262247795712, 261841127744, 261429408000, 261012636480, 260590813184, 260163938112, 259732011264, 259295032640,
  258853002240, 258405920064, 257953786112, 257496600384, 257034362880, 256567073600, 256094732544, 255617339712, 255134895104, 254647398720,
  254154850560, 253657250624, 253154598912, 252646895424, 252134140160, 251616333120, 251093474304, 250565563712, 250032601344, 249494587200,
  248951521280, 248403403584, 247850234112, 247292012864, 246728739840, 246160415040, 245587038464, 245008610112, 244425129984, 243836598080,
  243243014400, 242644378944, 242040691712, 241431952704, 240818161920, 240199319360, 239575425024, 238946478912, 238312481024, 237673431360,
  237029329920, 236380176704, 235725971712, 235066714944, 234402406400, 233733046080, 233058633984, 232379170112, 231694654464, 231005087040,
  230310467840, 229610796864, 228906074112, 228196299584, 227481473280, 226761595200, 226036665344, 225306683712, 224571650304, 223831565120,
  223086428160, 222336239424, 221580998912, 220820706624, 220055362560, 219284966720, 218509519104, 217729019712, 216943468544, 216152865600,
  215357210880, 214556504384, 213750746112, 212939936064, 212124074240, 211303160640, 210477195264, 209646178112, 208810109184, 207968988480,
  207122816000, 206271591744, 205415315712, 204553987904, 203687608320, 202816176960, 201939693824, 201058158912, 200171572224, 199279933760,
  198383243520, 197481501504, 196574707712, 195662862144, 194745964800, 193824015680, 192897014784, 191964962112, 191027857664, 190085701440,
  189138493440, 188186233664, 187228922112, 186266558784, 185299143680, 184326676800, 183349158144, 182366587712, 181378965504, 180386291520,
  179388565760, 178385788224, 177377958912, 176365077824, 175347144960, 174324160320, 173296123904, 172263035712, 171224895744, 170181704000,
  169133460480, 168080165184, 167021818112, 165958419264, 164889968640, 163816466240, 162737912064, 161654306112, 160565648384, 159471938880,
  158373177600, 157269364544, 156160499712, 155046583104, 153927614720, 152803594560, 151674522624, 150540398912, 149401223424, 148256996160,
  147107717120, 145953386304, 144794003712, 143629569344, 142460083200, 141285545280, 140105955584, 138921314112, 137731620864, 136536875840,
  135337079040, 134132230464, 132922330112, 131707377984, 130487374080, 129262318400, 128032210944, 126797051712, 125556840704, 124311577920,
  123061263360, 121805897024, 120545478912, 119280009024, 118009487360, 116733913920, 115453288704, 114167611712, 112876882944, 111581102400,
  110280270080, 108974385984, 107663450112, 106347462464, 105026423040, 103700331840, 102369188864, 101032994112, 99691747584, 98345449280,
  96994099200, 95637697344, 94276243712, 92909738304, 91538181120, 90161572160, 88779911424, 87393198912, 86001434624, 84604618560,
  83202750720, 81795831104, 80383859712, 78966836544, 77544761600, 76117634880, 74685456384, 73248226112, 71805944064, 70358610240,
  68906224640, 67448787264, 65986298112, 64518757184, 63046164480, 61568520000, 60085823744, 58598075712, 57105275904, 55607424320,
  54104520960, 52596565824, 51083558912, 49565500224, 48042389760, 46514227520, 44981013504, 43442747712, 41899430144, 40351060800,
  38797639680, 37239166784, 35675642112, 34107065664, 32533437440, 30954757440, 29371025664, 27782242112, 26188406784, 24589519680,
  22985580800, 21376590144, 19762547712, 18143453504, 16519307520, 14890109760, 13255860224, 11616558912, 9972205824, 8322800960,
  6668344320, 5008835904, 3344275712, 1674663744, 0]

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
[0, 239374886, 478030276, 715966172, 953182575, 1189679487, 1425456910, 1660514844, 1894853292, 2128472255,
  2361371734, 2593551731, 2825012248, 3055753286, 3285774846, 3515076930, 3743659539, 3971522674, 4198666336, 4425090527,
  4650795247, 4875780497, 5100046278, 5323592590, 5546419433, 5768526808, 5989914715, 6210583154, 6430532124, 6649761625,
  6868271656, 7086062217, 7303133307, 7519484924, 7735117067, 7950029735, 8164222927, 8377696640, 8590450873, 8802485623,
  9013800889, 9224396668, 9434272958, 9643429756, 9851867059, 10059584865, 10266583171, 10472861974, 10678421270, 10883261057,
  11087381332, 11290782091, 11493463332, 11695425051, 11896667244, 12097189909, 12296993042, 12496076640, 12694440699, 12892085217,
  13089010190, 13285215615, 13480701489, 13675467809, 13869514572, 14062841775, 14255449416, 14447337492, 14638506001, 14828954940,
  15018684307, 15207694101, 15395984319, 15583554960, 15770406023, 15956537506, 16141949408, 16326641729, 16510614468, 16693867625,
  16876401199, 17058215191, 17239309601, 17419684429, 17599339677, 17778275346, 17956491437, 18133987952, 18310764893, 18486822262,
  18662160062, 18836778296, 19010676966, 19183856076, 19356315630, 19528055632, 19699076086, 19869376996, 20038958367, 20207820205,
  20375962514, 20543385300, 20710088569, 20876072327, 21041336580, 21205881335, 21369706598, 21532812377, 21695198678, 21856865509,
  22017812877, 22178040790, 22337549255, 22496338280, 22654407874, 22811758044, 22968388798, 23124300144, 23279492091, 23433964646,
  23587717818, 23740751614, 23893066042, 24044661110, 24195536826, 24345693197, 24495130230, 24643847932, 24791846310, 24939125370,
  25085685117, 25231525557, 25376646695, 25521048536, 25664731083, 25807694339, 25949938307, 26091462988, 26232268383, 26372354492,
  26511721315, 26650368849, 26788297090, 26925506035, 27061995677, 27197766010, 27332817025, 27467148711, 27600761057, 27733654049,
  27865827672, 27997281909, 28128016743, 28258032155, 28387328126, 28515904635, 28643761662, 28770899185, 28897317182, 29023015631,
  29147994510, 29272253796, 29395793467, 29518613501, 29640713875, 29762094567, 29882755556, 30002696820, 30121918340, 30240420095,
  30358202065, 30475264232, 30591606579, 30707229088, 30822131744, 30936314531, 31049777435, 31162520443, 31274543544, 31385846727,
  31496429982, 31606293301, 31715436677, 31823860104, 31931563578, 32038547096, 32144810656, 32250354257, 32355177901, 32459281591,
  32562665330, 32665329124, 32767272980, 32868496907, 32969000915, 33068785016, 33167849223, 33266193550, 33363818014, 33460722632,
  33556907424, 33652372410, 33747117612, 33841143053, 33934448757, 34027034751, 34118901061, 34210047716, 34300474745, 34390182179,
  34479170050, 34567438390, 34654987232, 34741816611, 34827926562, 34913317122, 34997988327, 35081940215, 35165172824, 35247686192,
  35329480358, 35410555362, 35490911244, 35570548043, 35649465799, 35727664552, 35805144342, 35881905209, 35957947192, 36033270330,
  36107874661, 36181760223, 36254927053, 36327375187, 36399104661, 36470115509, 36540407763, 36609981456, 36678836617, 36746973274,
  36814391454, 36881091182, 36947072480, 37012335368, 37076879863, 37140705981, 37203813734, 37266203131, 37327874179, 37388826879,
  37449061231, 37508577230, 37567374867, 37625454128, 37682814996, 37739457448, 37795381457, 37850586989, 37905074005, 37958842461,
  38011892306, 38064223481, 38115835923, 38166729558, 38216904307, 38266360082, 38315096785, 38363114311, 38410412543, 38456991355,
  38502850610, 38547990159, 38592409840, 38636109479, 38679088887, 38721347861, 38762886179, 38803703604, 38843799915, 38883174911,
  38921828406, 38959760233, 38996970239, 39033458287, 39069224261, 39104268056, 39138589581, 39172188760, 39205065531, 39237219845,
  39268651667, 39299360975, 39329347758, 39358612019, 39387153772, 39414973041, 39442069863, 39468444284, 39494096361, 39519026161,
  39543233759, 39566719240, 39589482698, 39611524235, 39632843961, 39653441994, 39673318458, 39692473485, 39710907213, 39728619787,
  39745611358, 39761882081, 39777432117, 39792261632, 39806370796, 39819759783, 39832428772, 39844377944, 39855607488, 39866117606,
  39875908502, 39884980381, 39893333448, 39900967909, 39907883970, 39914081837, 39919561716, 39924323816, 39928368345, 39931695508,
  39934305510, 39936198551, 39937374829, 39937834538, 39937577870, 39936605013, 39934916149, 39932511456, 39929391108, 39925555273,
  39921004113, 39915737784, 39909756436, 39903060215, 39895649260, 39887523703, 39878683665, 39869129261, 39858860594, 39847877760,
  39836180843, 39823769918, 39810645048, 39796806284, 39782253666, 39766987222, 39751006966, 39734312899, 39716905009, 39698783270,
  39679947640, 39660398061, 39640134458, 39619156740, 39597464798, 39575058505, 39551937715, 39528102263, 39503551962, 39478286605,
  39452305963, 39425609784, 39398197794, 39370069691, 39341225151, 39311663821, 39281385321, 39250389244, 39218675151, 39186242575,
  39153091015, 39119219937, 39084628772, 39049316914, 39013283718, 38976528500, 38939050533, 38900849045, 38861923220, 38822272192,
  38781895044, 38740790805, 38698958447, 38656396880, 38613104951, 38569081437, 38524325043, 38478834394, 38432608030, 38385644401,
  38337941855, 38289498631, 38240312848, 38190382489, 38139705384, 38088279189, 38036101349, 37983173988, 37929499273, 37875079252,
  37819915811, 37764010884, 37707366366, 37649984836, 37591867512, 37533016221, 37473432752, 37413118857, 37352076251, 37290306611,
  37227811578, 37164592754, 37100651658, 37035989819, 36970608727, 36904509834, 36837694555, 36770164267, 36701920261, 36632963838,
  36563296260, 36492918751, 36421832497, 36350038595, 36277538153, 36204332240, 36130421886, 36055808082, 35980491778, 35904473884,
  35827755271, 35750336715, 35672219006, 35593402893, 35513889083, 35433678242, 35352770994, 35271168595, 35188872819, 35105884031,
  35022202666, 34937829000, 34852763266, 34767005769, 34680556650, 34593416004, 34505584612, 34417062468, 34327849522, 34237945673,
  34147350773, 34056064623, 33964086977, 33871417668, 33778056344, 33684002603, 33589255988, 33493816128, 33397682456, 33300854350,
  33203331276, 33105112495, 33006197654, 32906586042, 32806276735, 32705268747, 32603561029, 32501152467, 32398042041, 32294228500,
  32189710525, 32084486725, 31978555636, 31871915893, 31764565880, 31656503901, 31547728181, 31438237124, 31328028924, 31217101284,
  31105452238, 30993079630, 30879981037, 30766154253, 30651596625, 30536305794, 30420278847, 30303513056, 30186005492, 30067753090,
  29948752684, 29829000948, 29708494383, 29587229374, 29465202151, 29342408784, 29218845192, 29094507075, 28969390137, 28843489688,
  28716800830, 28589318444, 28461037176, 28331951419, 28202055304, 28071342671, 27939807059, 27807441676, 27674239464, 27540192866,
  27405293909, 27269534164, 27132904703, 26995396046, 26856998104, 26717700108, 26577490561, 26436357045, 26294286154, 26151263337,
  26007272697, 25862296748, 25716316049, 25569308756, 25421249958, 25272109959, 25122494311, 24972410938, 24821846459, 24670781891,
  24519225175, 24367173431, 24214717353, 24061682642, 23908149583, 23754115165, 23599576334, 23444529996, 23288973012, 23132902201,
  22976314336, 22819200243, 22661562508, 22503397764, 22344702593, 22185473529, 22025707051, 21865393398, 21704535141, 21543128600,
  21381170049, 21218655680, 21055575171, 20891931081, 20727719446, 20562936210, 20397577265, 20231638436, 20065115479, 19898004079,
  19730292921, 19561984478, 19393074212, 19223557505, 19053429656, 18882685884, 18711409095, 18539667667, 18367280261, 18194256490,
  18020576075, 17846233516, 17671238600, 17495570239, 17319222639, 17142284917, 16964655881, 16786329350, 16607299048, 16427558538,
  16247101264, 16065920548, 15884026688, 15701395522, 15518019928, 15333892590, 15149024062, 14963388665, 14776978608, 14589804600,
  14401839703, 14213133110, 14023637962, 13833326003, 13642188228, 13450215360, 13257397902, 13063746964, 12869231634, 12673841632,
  12477566416, 12280395107, 12082339015, 11883364127, 11683458587, 11482610206, 11280840726, 11078120996, 10874385634, 10669675189,
  10463963187, 10257212514, 10049449030, 9840612574, 9630738570, 9419752622, 9207675932, 8994479708, 8780143127, 8564650280,
  8347976893, 8130097488, 7910993169, 7690640301, 7469014384, 7246091694, 7021839921, 6796255027, 6569281682, 6340888057,
  6111040594, 5879703559, 5646838757, 5412406408, 5176362958, 4938662981, 4699257138, 4458103982, 4215131651, 3970278345,
  3723477036, 3474654203, 3223729156, 2970613469, 2715208581, 2457408932, 2197083427, 1934091102, 1668269853, 1399430096,
  1127349309, 851755832, 572317886, 288615006, 0]

private def eVec130 : List Nat :=
[0, 6408915, 12805043, 19188262, 25558448, 31915480, 38259235, 44589592, 50906431, 57209631,
  63499074, 69774639, 76036208, 82283665, 88516890, 94735768, 100940183, 107130018, 113305158, 119465490,
  125610899, 131741271, 137856494, 143956456, 150041045, 156110150, 162163661, 168201466, 174223458, 180229527,
  186219565, 192193465, 198151119, 204092421, 210017265, 215925545, 221817158, 227691999, 233549964, 239390951,
  245214857, 251021581, 256811021, 262583077, 268337649, 274074638, 279793944, 285495470, 291179119, 296844793,
  302492396, 308121832, 313733007, 319325825, 324900194, 330456020, 335993210, 341511672, 347011314, 352492047,
  357953780, 363396424, 368819889, 374224087, 379608931, 384974333, 390320208, 395646470, 400953033, 406239812,
  411506725, 416753688, 421980618, 427187433, 432374052, 437540394, 442686380, 447811929, 452916963, 458001405,
  463065175, 468108198, 473130397, 478131697, 483112022, 488071299, 493009453, 497926413, 502822104, 507696456,
  512549398, 517380858, 522190768, 526979058, 531745659, 536490504, 541213525, 545914656, 550593831, 555250984,
  559886051, 564498968, 569089672, 573658099, 578204188, 582727877, 587229105, 591707813, 596163940, 600597428,
  605008219, 609396255, 613761479, 618103834, 622423266, 626719719, 630993138, 635243471, 639470663, 643674662,
  647855417, 652012876, 656146989, 660257706, 664344977, 668408754, 672448988, 676465633, 680458642, 684427968,
  688373566, 692295391, 696193399, 700067546, 703917790, 707744087, 711546396, 715324676, 719078886, 722808987,
  726514939, 730196703, 733854242, 737487519, 741096495, 744681135, 748241404, 751777266, 755288688, 758775634,
  762238073, 765675971, 769089297, 772478020, 775842108, 779181532, 782496262, 785786270, 789051527, 792292006,
  795507680, 798698523, 801864509, 805005613, 808121810, 811213079, 814279394, 817320734, 820337077, 823328402,
  826294689, 829235917, 832152068, 835043123, 837909064, 840749875, 843565537, 846356036, 849121356, 851861483,
  854576403, 857266101, 859930566, 862569786, 865183748, 867772443, 870335859, 872873989, 875386821, 877874350,
  880336565, 882773462, 885185033, 887571273, 889932176, 892267739, 894577956, 896862826, 899122344, 901356510,
  903565322, 905748779, 907906881, 910039628, 912147022, 914229063, 916285755, 918317100, 920323101, 922303762,
  924259089, 926189085, 928093758, 929973113, 931827157, 933655897, 935459342, 937237501, 938990382, 940717996,
  942420352, 944097461, 945749335, 947375986, 948977427, 950553669, 952104728, 953630617, 955131351, 956606944,
  958057413, 959482774, 960883044, 962258240, 963608380, 964933481, 966233564, 967508646, 968758749, 969983891,
  971184095, 972359381, 973509771, 974635288, 975735953, 976811791, 977862825, 978889078, 979890577, 980867344,
  981819408, 982746792, 983649523, 984527630, 985381137, 986210075, 987014469, 987794350, 988549746, 989280687,
  989987202, 990669321, 991327076, 991960498, 992569617, 993154467, 993715078, 994251484, 994763718, 995251814,
  995715804, 996155724, 996571608, 996963490, 997331407, 997675393, 997995486, 998291721, 998564135, 998812767,
  999037655, 999238839, 999416361, 999570260, 999700579, 999807361, 999890650, 999950489, 999986924, 1000000000,
  999989764, 999956262, 999899543, 999819654, 999716646, 999590566, 999441465, 999269395, 999074406, 998856551,
  998615881, 998352450, 998066312, 997757520, 997426129, 997072195, 996695772, 996296917, 995875686, 995432137,
  994966326, 994478312, 993968153, 993435908, 992881635, 992305394, 991707246, 991087250, 990445467, 989781959,
  989096785, 988390009, 987661692, 986911897, 986140686, 985348122, 984534268, 983699189, 982842948, 981965608,
  981067235, 980147893, 979207647, 978246563, 977264704, 976262138, 975238930, 974195145, 973130851, 972046114,
  970940999, 969815575, 968669908, 967504065, 966318114, 965112121, 963886156, 962640284, 961374575, 960089097,
  958783917, 957459105, 956114727, 954750853, 953367552, 951964893, 950542943, 949101772, 947641449, 946162043,
  944663623, 943146259, 941610019, 940054973, 938481191, 936888741, 935277693, 933648117, 932000082, 930333658,
  928648914, 926945920, 925224745, 923485460, 921728133, 919952835, 918159634, 916348601, 914519805, 912673316,
  910809203, 908927536, 907028384, 905111817, 903177905, 901226715, 899258319, 897272785, 895270183, 893250582,
  891214050, 889160658, 887090473, 885003566, 882900005, 880779859, 878643196, 876490086, 874320596, 872134796,
  869932754, 867714538, 865480217, 863229858, 860963530, 858681301, 856383239, 854069465, 851740100, 849395264,
  847035077, 844659656, 842269118, 839863581, 837443158, 835007965, 832558115, 830093722, 827614896, 825121749,
  822614391, 820092932, 817557479, 815008141, 812445024, 809868235, 807277878, 804674058, 802056878, 799426442,
  796782850, 794126205, 791456607, 788774155, 786078949, 783371085, 780650663, 777917778, 775172526, 772415002,
  769645301, 766863517, 764069742, 761264068, 758446588, 755617392, 752776569, 749924210, 747060404, 744185237,
  741298799, 738401175, 735492451, 732572713, 729642045, 726700533, 723748258, 720785304, 717811753, 714827687,
  711833185, 708828330, 705813200, 702787874, 699752431, 696706949, 693651504, 690586174, 687511034, 684426160,
  681331627, 678227509, 675113880, 671990813, 668858381, 665716655, 662565708, 659405609, 656236430, 653058240,
  649871109, 646675106, 643470298, 640256753, 637034539, 633803722, 630564369, 627316545, 624060315, 620795744,
  617522896, 614241835, 610952624, 607655326, 604350002, 601036715, 597715526, 594386495, 591049684, 587705151,
  584352956, 580993159, 577625817, 574250989, 570868732, 567479103, 564082160, 560677958, 557266553, 553848000,
  550422356, 546989673, 543550007, 540103410, 536649937, 533189640, 529722572, 526248785, 522768330, 519281259,
  515787622, 512287471, 508780855, 505267824, 501748427, 498222713, 494690732, 491152530, 487608157, 484057659,
  480501083, 476938477, 473369886, 469795357, 466214936, 462628668, 459042400, 455456132, 451869864, 448283596,
  444697328, 441111060, 437524792, 433938524, 430352256, 426765988, 423179720, 419593452, 416007184, 412420916,
  408834648, 405248380, 401662112, 398075844, 394489576, 390903308, 387317040, 383730772, 380144504, 376558236,
  372971968, 369385700, 365799432, 362213164, 358626896, 355040628, 351454360, 347868092, 344281824, 340695555,
  337109286, 333523017, 329936748, 326350479, 322764210, 319177941, 315591672, 312005403, 308419134, 304832865,
  301246596, 297660327, 294074058, 290487789, 286901520, 283315251, 279728982, 276142713, 272556444, 268970175,
  265383906, 261797637, 258211368, 254625099, 251038830, 247452561, 243866292, 240280023, 236693754, 233107485,
  229521216, 225934947, 222348678, 218762409, 215176140, 211589871, 208003602, 204417333, 200831064, 197244795,
  193658526, 190072257, 186485988, 182899719, 179313450, 175727181, 172140912, 168554643, 164968374, 161382105,
  157795836, 154209567, 150623298, 147037029, 143450760, 139864491, 136278222, 132691953, 129105684, 125519415,
  121933146, 118346877, 114760608, 111174339, 107588070, 104001801, 100415532, 96829263, 93242994, 89656725,
  86070456, 82484187, 78897918, 75311649, 71725380, 68139111, 64552842, 60966573, 57380304, 53794035,
  50207766, 46621497, 43035228, 39448959, 35862690, 32276421, 28690152, 25103883, 21517614, 17931345,
  14345076, 10758807, 7172538, 3586269, 0]

private def u130 : List Nat :=
[0, 239374887, 478030277, 715966173, 953182577, 1189679489, 1425456912, 1660514846, 1894853295, 2128472258,
  2361371737, 2593551735, 2825012252, 3055753290, 3285774850, 3515076935, 3743659544, 3971522679, 4198666341, 4425090533,
  4650795253, 4875780503, 5100046285, 5323592597, 5546419440, 5768526815, 5989914723, 6210583162, 6430532132, 6649761633,
  6868271665, 7086062226, 7303133316, 7519484933, 7735117077, 7950029745, 8164222937, 8377696651, 8590450884, 8802485634,
  9013800900, 9224396680, 9434272970, 9643429768, 9851867071, 10059584878, 10266583184, 10472861987, 10678421283, 10883261071,
  11087381346, 11290782105, 11493463346, 11695425066, 11896667259, 12097189924, 12296993057, 12496076656, 12694440715, 12892085233,
  13089010206, 13285215631, 13480701506, 13675467826, 13869514589, 14062841792, 14255449434, 14447337510, 14638506019, 14828954958,
  15018684326, 15207694120, 15395984338, 15583554979, 15770406043, 15956537526, 16141949428, 16326641749, 16510614488, 16693867646,
  16876401220, 17058215212, 17239309622, 17419684451, 17599339699, 17778275368, 17956491459, 18133987974, 18310764916, 18486822285,
  18662160085, 18836778319, 19010676989, 19183856100, 19356315654, 19528055656, 19699076110, 19869377021, 20038958392, 20207820230,
  20375962539, 20543385325, 20710088595, 20876072353, 21041336606, 21205881361, 21369706624, 21532812404, 21695198705, 21856865536,
  22017812904, 22178040817, 22337549283, 22496338308, 22654407902, 22811758072, 22968388826, 23124300172, 23279492120, 23433964675,
  23587717847, 23740751643, 23893066071, 24044661140, 24195536856, 24345693227, 24495130260, 24643847962, 24791846340, 24939125401,
  25085685148, 25231525588, 25376646726, 25521048567, 25664731114, 25807694371, 25949938339, 26091463020, 26232268415, 26372354524,
  26511721347, 26650368882, 26788297123, 26925506068, 27061995710, 27197766043, 27332817058, 27467148745, 27600761091, 27733654083,
  27865827706, 27997281943, 28128016777, 28258032189, 28387328161, 28515904670, 28643761697, 28770899220, 28897317217, 29023015666,
  29147994546, 29272253832, 29395793503, 29518613537, 29640713911, 29762094603, 29882755592, 30002696856, 30121918377, 30240420132,
  30358202102, 30475264269, 30591606616, 30707229125, 30822131781, 30936314568, 31049777473, 31162520481, 31274543582, 31385846765,
  31496430020, 31606293339, 31715436715, 31823860142, 31931563617, 32038547135, 32144810695, 32250354296, 32355177940, 32459281630,
  32562665369, 32665329163, 32767273019, 32868496947, 32969000955, 33068785056, 33167849263, 33266193590, 33363818054, 33460722672,
  33556907464, 33652372450, 33747117652, 33841143094, 33934448798, 34027034792, 34118901102, 34210047757, 34300474786, 34390182220,
  34479170091, 34567438431, 34654987273, 34741816652, 34827926604, 34913317164, 34997988369, 35081940257, 35165172866, 35247686234,
  35329480400, 35410555404, 35490911286, 35570548085, 35649465841, 35727664594, 35805144384, 35881905251, 35957947235, 36033270373,
  36107874704, 36181760266, 36254927096, 36327375230, 36399104704, 36470115552, 36540407806, 36609981499, 36678836660, 36746973317,
  36814391497, 36881091225, 36947072523, 37012335411, 37076879906, 37140706024, 37203813778, 37266203175, 37327874223, 37388826923,
  37449061275, 37508577274, 37567374911, 37625454172, 37682815040, 37739457492, 37795381501, 37850587033, 37905074049, 37958842505,
  38011892350, 38064223525, 38115835967, 38166729602, 38216904351, 38266360126, 38315096829, 38363114355, 38410412587, 38456991399,
  38502850654, 38547990203, 38592409884, 38636109523, 38679088931, 38721347905, 38762886223, 38803703648, 38843799959, 38883174955,
  38921828450, 38959760277, 38996970283, 39033458331, 39069224305, 39104268100, 39138589625, 39172188804, 39205065575, 39237219889,
  39268651711, 39299361019, 39329347802, 39358612063, 39387153816, 39414973085, 39442069907, 39468444328, 39494096405, 39519026205,
  39543233803, 39566719284, 39589482742, 39611524279, 39632844005, 39653442038, 39673318502, 39692473529, 39710907257, 39728619831,
  39745611402, 39761882125, 39777432161, 39792261676, 39806370840, 39819759827, 39832428816, 39844377988, 39855607532, 39866117650,
  39875908546, 39884980425, 39893333492, 39900967953, 39907884014, 39914081881, 39919561760, 39924323860, 39928368389, 39931695552,
  39934305554, 39936198595, 39937374873, 39937834582, 39937577913, 39936605056, 39934916192, 39932511499, 39929391151, 39925555316,
  39921004156, 39915737827, 39909756479, 39903060258, 39895649303, 39887523746, 39878683708, 39869129304, 39858860637, 39847877803,
  39836180886, 39823769961, 39810645091, 39796806327, 39782253708, 39766987264, 39751007008, 39734312941, 39716905051, 39698783312,
  39679947682, 39660398103, 39640134500, 39619156782, 39597464840, 39575058547, 39551937757, 39528102305, 39503552004, 39478286646,
  39452306004, 39425609825, 39398197835, 39370069732, 39341225192, 39311663862, 39281385362, 39250389285, 39218675192, 39186242616,
  39153091056, 39119219977, 39084628812, 39049316954, 39013283758, 38976528540, 38939050573, 38900849085, 38861923260, 38822272232,
  38781895084, 38740790845, 38698958487, 38656396919, 38613104990, 38569081476, 38524325082, 38478834433, 38432608069, 38385644440,
  38337941894, 38289498670, 38240312887, 38190382527, 38139705422, 38088279227, 38036101387, 37983174026, 37929499311, 37875079290,
  37819915849, 37764010922, 37707366404, 37649984873, 37591867549, 37533016258, 37473432789, 37413118894, 37352076288, 37290306648,
  37227811615, 37164592791, 37100651694, 37035989855, 36970608763, 36904509870, 36837694591, 36770164303, 36701920297, 36632963874,
  36563296296, 36492918786, 36421832532, 36350038630, 36277538188, 36204332275, 36130421921, 36055808117, 35980491813, 35904473918,
  35827755305, 35750336749, 35672219040, 35593402927, 35513889117, 35433678276, 35352771028, 35271168628, 35188872852, 35105884064,
  35022202699, 34937829033, 34852763299, 34767005802, 34680556683, 34593416036, 34505584644, 34417062500, 34327849554, 34237945705,
  34147350805, 34056064655, 33964087009, 33871417699, 33778056375, 33684002634, 33589256019, 33493816159, 33397682487, 33300854381,
  33203331306, 33105112525, 33006197684, 32906586072, 32806276765, 32705268777, 32603561059, 32501152497, 32398042070, 32294228529,
  32189710554, 32084486754, 31978555665, 31871915922, 31764565909, 31656503929, 31547728209, 31438237152, 31328028952, 31217101312,
  31105452266, 30993079658, 30879981064, 30766154280, 30651596652, 30536305821, 30420278874, 30303513083, 30186005519, 30067753116,
  29948752710, 29829000974, 29708494409, 29587229400, 29465202177, 29342408809, 29218845217, 29094507100, 28969390162, 28843489713,
  28716800855, 28589318469, 28461037200, 28331951443, 28202055328, 28071342695, 27939807083, 27807441700, 27674239488, 27540192889,
  27405293932, 27269534187, 27132904726, 26995396069, 26856998127, 26717700130, 26577490583, 26436357067, 26294286176, 26151263359,
  26007272719, 25862296769, 25716316070, 25569308777, 25421249979, 25272109980, 25122494332, 24972410959, 24821846479, 24670781911,
  24519225195, 24367173451, 24214717373, 24061682662, 23908149602, 23754115184, 23599576353, 23444530015, 23288973031, 23132902220,
  22976314354, 22819200261, 22661562526, 22503397782, 22344702611, 22185473547, 22025707069, 21865393415, 21704535158, 21543128617,
  21381170066, 21218655697, 21055575188, 20891931097, 20727719462, 20562936226, 20397577281, 20231638452, 20065115495, 19898004094,
  19730292936, 19561984493, 19393074227, 19223557520, 19053429671, 18882685899, 18711409109, 18539667681, 18367280275, 18194256504,
  18020576089, 17846233530, 17671238613, 17495570252, 17319222652, 17142284930, 16964655894, 16786329363, 16607299060, 16427558550,
  16247101276, 16065920560, 15884026700, 15701395534, 15518019940, 15333892601, 15149024073, 14963388676, 14776978619, 14589804611,
  14401839714, 14213133120, 14023637972, 13833326013, 13642188238, 13450215370, 13257397912, 13063746973, 12869231643, 12673841641,
  12477566425, 12280395116, 12082339024, 11883364136, 11683458595, 11482610214, 11280840734, 11078121004, 10874385642, 10669675197,
  10463963194, 10257212521, 10049449037, 9840612581, 9630738577, 9419752629, 9207675938, 8994479714, 8780143133, 8564650286,
  8347976899, 8130097494, 7910993175, 7690640306, 7469014389, 7246091699, 7021839926, 6796255032, 6569281687, 6340888061,
  6111040598, 5879703563, 5646838761, 5412406412, 5176362962, 4938662984, 4699257141, 4458103985, 4215131654, 3970278348,
  3723477039, 3474654206, 3223729158, 2970613471, 2715208583, 2457408934, 2197083429, 1934091104, 1668269854, 1399430097,
  1127349310, 851755833, 572317887, 288615007, 0]

private def c169_out : List Nat :=
[0, 217825224, 435014563, 651567739, 867484474, 1082764491, 1297407515, 1511413270, 1724781480, 1937511872,
  2149604172, 2361058107, 2571873404, 2782049790, 2991586995, 3200484747, 3408742776, 3616360811, 3823338583, 4029675822,
  4235372259, 4440427626, 4644841654, 4848614074, 5051744619, 5254233021, 5456079012, 5657282324, 5857842690, 6057759843,
  6257033514, 6455663436, 6653649341, 6850990961, 7047688028, 7243740275, 7439147434, 7633909237, 7828025418, 8021495709,
  8214319845, 8406497560, 8598028588, 8788912665, 8979149526, 9168738907, 9357680546, 9545974181, 9733619550, 9920616392,
  10106964448, 10292663458, 10477713165, 10662113311, 10845863640, 11028963897, 11211413828, 11393213180, 11574361701, 11754859140,
  11934705247, 12113899774, 12292442473, 12470333098, 12647571403, 12824157145, 13000090082, 13175369972, 13349996576, 13523969654,
  13697288969, 13869954285, 14041965367, 14213321982, 14384023898, 14554070884, 14723462711, 14892199150, 15060279976, 15227704963,
  15394473887, 15560586526, 15726042659, 15890842067, 16054984531, 16218469834, 16381297760, 16543468095, 16704980627, 16865835143,
  17026031433, 17185569287, 17344448498, 17502668859, 17660230164, 17817132208, 17973374789, 18128957704, 18283880752, 18438143733,
  18591746448, 18744688699, 18896970289, 19048591021, 19199550701, 19349849134, 19499486127, 19648461486, 19796775020, 19944426537,
  20091415847, 20237742759, 20383407083, 20528408631, 20672747214, 20816422643, 20959434730, 21101783288, 21243468129, 21384489066,
  21524845911, 21664538477, 21803566576, 21941930021, 22079628624, 22216662197, 22353030552, 22488733499, 22623770849, 22758142412,
  22891847997, 23024887412, 23157260465, 23288966962, 23420006708, 23550379506, 23680085160, 23809123470, 23937494235, 24065197253,
  24192232320, 24318599229, 24444297772, 24569327737, 24693688911, 24817381077, 24940404016, 25062757505, 25184441319, 25305455228,
  25425798999, 25545472394, 25664475172, 25782807086, 25900467884, 26017457309, 26133775099, 26249420984, 26364394689, 26478695930,
  26592324415, 26705279867, 26817562023, 26929170636, 27040105472, 27150366309, 27259952937, 27368865159, 27477102789, 27584665653,
  27691553588, 27797766442, 27903304074, 28008166354, 28112353162, 28215864390, 28318699939, 28420859720, 28522343653, 28623151669,
  28723283708, 28822739719, 28921519659, 29019623496, 29117051206, 29213802774, 29309878193, 29405277466, 29500000602, 29594047618,
  29687418539, 29780113398, 29872132234, 29963475094, 30054142031, 30144133105, 30233448383, 30322087938, 30410051849, 30497340202,
  30583953088, 30669890605, 30755152856, 30839739949, 30923651997, 31006889118, 31089451439, 31171339088, 31252552198, 31333090905,
  31412955352, 31492145684, 31570662051, 31648504606, 31725673507, 31802168914, 31877990991, 31953139905, 32027615826, 32101418927,
  32174549383, 32247007373, 32318793076, 32389906675, 32460348355, 32530118302, 32599216703, 32667643748, 32735399628, 32802484535,
  32868898662, 32934642203, 32999715352, 33064118305, 33127851257, 33190914404, 33253307941, 33315032064, 33376086968, 33436472848,
  33496189901, 33555238329, 33613618333, 33671330111, 33728373861, 33784749778, 33840458056, 33895498885, 33949872453, 34003578949,
  34056618558, 34108991463, 34160697842, 34211737870, 34262111719, 34311819556, 34360861544, 34409237842, 34456948605, 34503993982,
  34550374119, 34596089155, 34641139225, 34685524458, 34729244977, 34772300901, 34814692344, 34856419412, 34897482205, 34937880816,
  34977615329, 35016685823, 35055092368, 35092835026, 35129913850, 35166328885, 35202080168, 35237167725, 35271591573, 35305351720,
  35338448164, 35370880893, 35402649883, 35433755099, 35464196495, 35493974012, 35523087580, 35551537115, 35579322521, 35606443687,
  35632900489, 35658692788, 35683820430, 35708283246, 35732081050, 35755213641, 35777680798, 35799482285, 35820617845, 35841087204,
  35860890067, 35880026118, 35898495022, 35916296419, 35933429927, 35949895139, 35965691624, 35980818923, 35995276549, 36009063988,
  36022180695, 36034626093, 36046399572, 36057500487, 36067928155, 36077681854, 36086760822, 36095164250, 36102891284, 36109941020,
  36116312498, 36122004701, 36127016548, 36131346888, 36134994494, 36137958055, 36140236164, 36141827304, 36142729824, 36142945495,
  36142476430, 36141324890, 36139492566, 36136981127, 36133792196, 36129927402, 36125388351, 36120176631, 36114293808, 36107741401,
  36100520936, 36092633917, 36084081828, 36074866132, 36064988245, 36054449535, 36043251404, 36031395288, 36018882492, 36005714273,
  35991891978, 35977416906, 35962290363, 35946513775, 35930088349, 35913015242, 35895295619, 35876930682, 35857921554, 35838269336,
  35817975109, 35797039932, 35775464844, 35753250892, 35730399102, 35706910448, 35682785882, 35658026367, 35632632843, 35606606293,
  35579947613, 35552657582, 35524737023, 35496186735, 35467008049, 35437201258, 35406767128, 35375706402, 35344019800, 35311708022,
  35278771742, 35245211613, 35211028265, 35176222270, 35140794211, 35104744649, 35068074120, 35030783137, 34992872189, 34954341704,
  34915192123, 34875423863, 34835037316, 34794032849, 34752410767, 34710171386, 34667314998, 34623841870, 34579752241, 34535046326,
  34489724312, 34443786361, 34397232565, 34350063032, 34302277841, 34253877044, 34204860664, 34155228697, 34104981628, 34054120345,
  34002644657, 33950554431, 33897849415, 33844529326, 33790593940, 33736042909, 33680875855, 33625092927, 33568693676, 33511677618,
  33454044236, 33395792976, 33336923250, 33277434434, 33217325967, 33156597149, 33095247243, 33033275472, 32970681127, 32907463350,
  32843621242, 32779153973, 32714060559, 32648340311, 32581992269, 32515015311, 32447408267, 32379169920, 32310299003, 32240794323,
  32170654512, 32099878147, 32028463752, 31956409795, 31883714821, 31810377181, 31736395166, 31661767005, 31586491066, 31510565554,
  31433988297, 31356757377, 31278870729, 31200326082, 31121121330, 31041254024, 30960721939, 30879522423, 30797652964, 30715110896,
  30631893444, 30547997755, 30463420850, 30378159616, 30292210846, 30205571213, 30118237264, 30030205426, 29941471955, 29852033105,
  29761884825, 29671022899, 29579442937, 29487140364, 29394110403, 29300348072, 29205848160, 29110605216, 29014613529, 28917867176,
  28820359844, 28722084890, 28623035312, 28523203714, 28422582264, 28321162653, 28218936035, 28115892989, 28012023372, 27907316264,
  27801759844, 27695341234, 27588046308, 27479859402, 27370762962, 27260737005, 27149757457, 27038388368, 26926689577, 26814688330,
  26702290206, 26589493402, 26476291829, 26362687912, 26248679792, 26134265589, 26019443402, 25904206924, 25788558606, 25672496487,
  25556018586, 25439122901, 25321802886, 25204051912, 25085877021, 24967285340, 24848256258, 24728782916, 24608881861, 24488546202,
  24367778478, 24246600379, 24124976128, 24002898582, 23880370233, 23757398508, 23633971202, 23510085886, 23385740090, 23260931337,
  23135657107, 23009919955, 22883717332, 22757041484, 22629889755, 22502264732, 22374163728, 22245594662, 22116544153, 21986993213,
  21856949782, 21726410975, 21595467486, 21463945011, 21331923833, 21199400938, 21066373269, 20932837728, 20798791175, 20664230424,
  20529152245, 20393547461, 20257418655, 20120762456, 19983575443, 19845854146, 19707595041, 19568788363, 19429436680, 19289536307,
  19149083515, 19008074491, 18866498910, 18724359327, 18581651773, 18438372189, 18294516462, 18150080412, 18005059791, 17859450279,
  17713240557, 17566433093, 17419023344, 17271006686, 17122378414, 16973133741, 16823355569, 16673112269, 16522222498, 16370695862,
  16218512077, 16065665636, 15912166320, 15757993035, 15603139981, 15447696268, 15291560696, 15134727079, 14977189132, 14818940411,
  14659974353, 14500284273, 14339880460, 14178738744, 14016851995, 13854212888, 13690831968, 13526683547, 13361759825, 13196071501,
  13029591627, 12862369385, 12694357906, 12525528923, 12355873420, 12185382107, 12014045475, 11841874622, 11668838624, 11494927186,
  11320129753, 11144435431, 10967855516, 10790355978, 10611924945, 10432550212, 10252253502, 10071005648, 9888741248, 9705500830,
  9521257900, 9335975322, 9149678933, 8962308549, 8773899569, 8584377571, 8393763729, 8202029222, 8009153197, 7815119712,
  7619904459, 7423481924, 7225833173, 7026934530, 6826761452, 6625290168, 6422488319, 6218351815, 6012825268, 5805876788,
  5597472751, 5387577351, 5176152316, 4963157781, 4748550098, 4532283739, 4314309252, 4094585065, 3873039174, 3649609623,
  3424229204, 3196824191, 2967313658, 2735608904, 2501611043, 2265214123, 2026286572, 1784686829, 1540252023, 1292791546,
  1042081444, 787847908, 529755579, 267376828, 0]

private def c170_out : List Nat :=
[0, 201916745, 403229326, 603937680, 804041744, 1003541456, 1202436754, 1400727577, 1598413863, 1795495552,
  1991972583, 2187844896, 2383112432, 2577775132, 2771832937, 2965285790, 3158133634, 3350376413, 3542014071, 3733046553,
  3923473805, 4113295773, 4302512405, 4491123648, 4679129452, 4866529766, 5053324541, 5239513729, 5425097282, 5610075153,
  5794447297, 5978213668, 6161374223, 6343928919, 6525877713, 6707220565, 6887957435, 7068088284, 7247613073, 7426531766,
  7604844327, 7782550721, 7959650913, 8136144871, 8312032564, 8487313960, 8661989029, 8836057743, 9009520074, 9182375995,
  9354625481, 9526268507, 9697305050, 9867735086, 10037558595, 10206775555, 10375385947, 10543389753, 10710786955, 10877577536,
  11043761480, 11209338773, 11374309401, 11538673351, 11702430612, 11865581172, 12028125021, 12190062150, 12351392550, 12512116214,
  12672233135, 12831743308, 12990646727, 13148943388, 13306633288, 13463716424, 13620192794, 13776062396, 13931325230, 14085981297,
  14240030596, 14393473130, 14546308900, 14698537908, 14850160158, 15001175653, 15151584397, 15301386394, 15450581648, 15599170165,
  15747151950, 15894527008, 16041295345, 16187456966, 16333011878, 16477960087, 16622301599, 16766036420, 16909164557, 17051686015,
  17193600800, 17334908918, 17475610374, 17615705174, 17755193323, 17894074824, 18032349682, 18170017901, 18307079483, 18443534431,
  18579382746, 18714624429, 18849259480, 18983287898, 19116709681, 19249524827, 19381733331, 19513335189, 19644330394, 19774718939,
  19904500814, 20033676009, 20162244511, 20290206307, 20417561381, 20544309716, 20670451293, 20795986090, 20920914083, 21045235247,
  21168949553, 21292056971, 21414557467, 21536451006, 21657737549, 21778417054, 21898489476, 22017954767, 22136812875, 22255063745,
  22372707318, 22489743532, 22606172319, 22721993608, 22837207324, 22951813386, 23065811708, 23179202200, 23291984766, 23404159304,
  23515725706, 23626683858, 23737033639, 23846774921, 23955907568, 24064431436, 24172346372, 24279652215, 24386348811, 24492436018,
  24597913703, 24702781747, 24807040039, 24910688477, 25013726967, 25116155423, 25217973768, 25319181932, 25419779853, 25519767477,
  25619144758, 25717911655, 25816068137, 25913614178, 26010549760, 26106874871, 26202589506, 26297693665, 26392187356, 26486070593,
  26579343394, 26672005784, 26764057794, 26855499462, 26946330830, 27036551946, 27126162862, 27215163637, 27303554332, 27391335015,
  27478505757, 27565066633, 27651017723, 27736359111, 27821090885, 27905213136, 27988725960, 28071629455, 28153923723, 28235608870,
  28316685005, 28397152239, 28477010687, 28556260466, 28634901697, 28712934503, 28790359009, 28867175341, 28943383628, 29018984000,
  29093976590, 29168361532, 29242138962, 29315309017, 29387871835, 29459827555, 29531176318, 29601918265, 29672053538, 29741582280,
  29810504633, 29878820740, 29946530745, 30013634791, 30080133021, 30146025578, 30211312604, 30275994241, 30340070631, 30403541914,
  30466408229, 30528669715, 30590326509, 30651378747, 30711826563, 30771670089, 30830909456, 30889544793, 30947576229, 31005003897,
  31061827927, 31118048446, 31173665578, 31228679444, 31283090160, 31336897840, 31390102594, 31442704530, 31494703752, 31546100360,
  31596894449, 31647086109, 31696675425, 31745662477, 31794047340, 31841830083, 31889010770, 31935589460, 31981566204, 32026941048,
  32071714032, 32115885189, 32159454546, 32202422123, 32244787935, 32286551989, 32327714284, 32368274811, 32408233552, 32447590482,
  32486345567, 32524498764, 32562050020, 32598999273, 32635346452, 32671091476, 32706234253, 32740774680, 32774712645, 32808048025,
  32840780684, 32872910475, 32904437238, 32935360801, 32965680978, 32995397571, 33024510368, 33053019143, 33080923654, 33108223645,
  33134918845, 33161008966, 33186493704, 33211372738, 33235645728, 33259312317, 33282372129, 33304824767, 33326669816, 33347906839,
  33368535377, 33388554950, 33407965052, 33426765154, 33444954701, 33462533112, 33479499776, 33495854055, 33511595280, 33526722750,
  33541235731, 33555133454, 33568415112, 33581079859, 33593126808, 33604555027, 33615363537, 33625551310, 33635117262, 33644060253,
  33652379079, 33660072466, 33667139066, 33673577445, 33679386074, 33684563317, 33689107405, 33693019781, 33696301870, 33698955439,
  33700982407, 33702384125, 33703161926, 33703317099, 33702850940, 33701764726, 33700059715, 33697737148, 33694798220, 33691244135,
  33687076077, 33682295212, 33676902686, 33670899602, 33664287017, 33657066022, 33649237744, 33640803182, 33631763290, 33622119112,
  33611871647, 33601021902, 33589571005, 33577519868, 33564869356, 33551620343, 33537773741, 33523330385, 33508291092, 33492656658,
  33476427861, 33459605460, 33442190222, 33424182897, 33405584185, 33386394764, 33366615326, 33346246541, 33325289123, 33303743702,
  33281610793, 33258890955, 33235584727, 33211693177, 33187216343, 33162154734, 33136508839, 33110279125, 33083466039, 33056070007,
  33028091433, 32999530700, 32970388135, 32940664078, 32910358848, 32879472740, 32848006029, 32815958966, 32783331744, 32750124570,
  32716337628, 32681971079, 32647025060, 32611499647, 32575394931, 32538710978, 32501447831, 32463605507, 32425184000, 32386183279,
  32346603286, 32306443898, 32265705007, 32224386480, 32182488155, 32140009846, 32096951338, 32053312907, 32009095227, 31964297903,
  31918920598, 31872962859, 31826424202, 31779304203, 31731602318, 31683317971, 31634451113, 31585001102, 31534967261, 31484348882,
  31433145222, 31381355505, 31328978918, 31276014716, 31222462015, 31168319893, 31113587393, 31058263623, 31002347547, 30945838088,
  30888734240, 30831034842, 30772739031, 30713845673, 30654353473, 30594261093, 30533567146, 30472270199, 30410368891, 30347861688,
  30284747005, 30221023204, 30156688592, 30091741552, 30026180277, 29960002901, 29893207497, 29825792278, 29757755294, 29689094223,
  29619806994, 29549891394, 29479345004, 29408165570, 29336350499, 29263897420, 29190803539, 29117066203, 29042682605, 28967649832,
  28891964894, 28815624675, 28738625928, 28660965314, 28582639374, 28503644525, 28423977065, 28343633124, 28262608831, 28180900010,
  28098502324, 28015411263, 27931622133, 27847130043, 27761929895, 27676016365, 27589383892, 27502026658, 27413938634, 27325113403,
  27235544220, 27145223987, 27054145211, 26962299970, 26869679865, 26776275965, 26682078768, 26587078055, 26491262833, 26394621218,
  26297140272, 26198805816, 26099602146, 25999511676, 25898514408, 25796586275, 25694270341, 25591564866, 25488529689, 25385192056,
  25281457546, 25177324356, 25072786397, 24967846094, 24862501588, 24756750999, 24650592426, 24544019562, 24437034858, 24329636353,
  24221822066, 24113589995, 24004933594, 23895846234, 23786334957, 23676406890, 23566041422, 23455231694, 23343994253, 23232322208,
  23120218098, 23007703612, 22894742975, 22781329043, 22667464308, 22553156197, 22438392505, 22323170802, 22207488620, 22091343481,
  21974732865, 21857659327, 21740120317, 21622108082, 21503619966, 21384658557, 21265221167, 21145315715, 21024928820, 20904041494,
  20782661677, 20660786484, 20538506609, 20415647748, 20292290184, 20168430902, 20044066847, 19919194920, 19793811980, 19667914842,
  19541500277, 19414559106, 19287093914, 19159101329, 19030577930, 18901520247, 18771924756, 18641781691, 18511093622, 18379856863,
  18248067685, 18115722275, 17982810308, 17849334339, 17715290399, 17580674429, 17445482316, 17309709880, 17173352873, 17036406975,
  16898860867, 16760717017, 16621970882, 16482617838, 16342653180, 16202072121, 16060957562, 15919377876, 15777151719, 15634288697,
  15490768525, 15346585697, 15201749995, 15056240323, 14910050882, 14763270782, 14615798824, 14467628820, 14318754487, 14169169380,
  14018866936, 13867840470, 13716100271, 13563622169, 13410399034, 13256423540, 13101706234, 12946221427, 12789961319, 12632936609,
  12475120349, 12316561721, 12157213856, 11997048487, 11836056597, 11674228898, 11511555880, 11348048641, 11183676257, 11018428433,
  10852294614, 10685263906, 10517347605, 10348511681, 10178744262, 10008033142, 9836400046, 9663815806, 9490215019, 9315638214,
  9140058898, 8963439934, 8785807159, 8607100389, 8427355023, 8246496639, 8064546411, 7881475518, 7697263107, 7511893235,
  7325341595, 7137582674, 6948597536, 6758362506, 6566853042, 6374045372, 6179907136, 5984434245, 5787571312, 5589286446,
  5389546023, 5188314237, 4985552816, 4781221894, 4575277824, 4367675078, 4158364205, 3947303632, 3734421355, 3519655418,
  3302938613, 3084197214, 2863350295, 2640309155, 2414974907, 2187241601, 1956977664, 1724041534, 1488270342, 1249473478,
  1007426990, 761857068, 512428352, 258713214, 0]

private def c171_out : List Nat :=
[0, 199286533, 397976165, 596068864, 793564598, 990463335, 1186765044, 1382469695, 1577577256, 1772087697,
  1966000988, 2159317099, 2352036001, 2544157665, 2735682063, 2926609166, 3116938948, 3306671381, 3495806440, 3684344098,
  3872284331, 4059627114, 4246372423, 4432520235, 4618070527, 4803023278, 4987378466, 5171136071, 5354296074, 5536858455,
  5718823196, 5900190279, 6080959688, 6261131407, 6440705420, 6619681714, 6798060274, 6975841088, 7153024144, 7329609431,
  7505596938, 7680986656, 7855778575, 8029972688, 8203568988, 8376567469, 8548968125, 8720770951, 8891975944, 9062583100,
  9232592417, 9402003894, 9570817529, 9739033323, 9906651277, 10073671392, 10240093671, 10405918116, 10571144732, 10735773523,
  10899804494, 11063237651, 11226073001, 11388310551, 11549950309, 11710992284, 11871436484, 12031282920, 12190531602, 12349182541,
  12507235749, 12664691238, 12821549021, 12977809111, 13133471521, 13288536266, 13443003361, 13596872821, 13750144661, 13902818897,
  14054895546, 14206374624, 14357256147, 14507540133, 14657226598, 14806315560, 14954807037, 15102701046, 15249997604, 15396696729,
  15542798439, 15688302751, 15833209682, 15977519250, 16121231472, 16264346364, 16406863944, 16548784227, 16690107229, 16830832966,
  16970961453, 17110492704, 17249426732, 17387763551, 17525503174, 17662645612, 17799190877, 17935138978, 18070489924, 18205243724,
  18339400385, 18472959912, 18605922311, 18738287585, 18870055736, 19001226765, 19131800671, 19261777452, 19391157104, 19519939621,
  19648124996, 19775713219, 19902704279, 20029098162, 20154894853, 20280094334, 20404696584, 20528701581, 20652109299, 20774919709,
  20897132781, 21018748481, 21139766771, 21260187611, 21380010958, 21499236764, 21617864978, 21735895545, 21853328406, 21970163498,
  22086400754, 22202040102, 22317081464, 22431524759, 22545369900, 22658616794, 22771265342, 22883315439, 22994766975, 23105619831,
  23215873883, 23325528997, 23434585032, 23543041839, 23650899259, 23758157141, 23864815344, 23970873737, 24076332197, 24181190615,
  24285448889, 24389106926, 24492164640, 24594621952, 24696478793, 24797735099, 24898390815, 24998445892, 25097900289, 25196753971,
  25295006910, 25392659085, 25489710480, 25586161087, 25682010902, 25777259929, 25871908177, 25965955660, 26059402398, 26152248416,
  26244493745, 26336138423, 26427182490, 26517625994, 26607468985, 26696711519, 26785353656, 26873395461, 26960837001, 27047678349,
  27133919581, 27219560776, 27304602018, 27389043394, 27472884993, 27556126909, 27638769239, 27720812082, 27802255540, 27883099719,
  27963344726, 28042990670, 28122037667, 28200485830, 28278335276, 28355586124, 28432238493, 28508292506, 28583748286, 28658605957,
  28732865646, 28806527480, 28879591588, 28952058098, 29023927140, 29095198845, 29165873343, 29235950766, 29305431246, 29374314914,
  29442601901, 29510292339, 29577386359, 29643884091, 29709785665, 29775091210, 29839800855, 29903914727, 29967432953, 30030355658,
  30092682965, 30154414996, 30215551871, 30276093709, 30336040627, 30395392738, 30454150159, 30512313007, 30569881397, 30626855442,
  30683235251, 30739020929, 30794212578, 30848810296, 30902814178, 30956224316, 31009040799, 31061263711, 31112893131, 31163929133,
  31214371787, 31264221156, 31313477300, 31362140272, 31410210120, 31457686885, 31504570603, 31550861304, 31596559011, 31641663741,
  31686175504, 31730094305, 31773420142, 31816153004, 31858292875, 31899839728, 31940793530, 31981154239, 32020921804, 32060096165,
  32098677254, 32136664991, 32174059289, 32210860050, 32247067166, 32282680518, 32317699977, 32352125404, 32385956646, 32419193540,
  32451835910, 32483883567, 32515336310, 32546193924, 32576456181, 32606122839, 32635193641, 32663668315, 32691546574, 32718828114,
  32745512616, 32771599743, 32797089141, 32821980438, 32846273242, 32869967142, 32893061708, 32915556489, 32937451011, 32958744780,
  32979437277, 32999527958, 33019016255, 33037901573, 33056183289, 33073860751, 33090933279, 33107400159, 33123260645, 33138513956,
  33153159274, 33167195742, 33180622463, 33193438494, 33205642848, 33217234486, 33228212317, 33238575192, 33248321899, 33257451159,
  33265961616, 33273851832, 33281120275, 33287765305, 33293785151, 33299181212, 33303954868, 33308107480, 33311640753, 33314556539,
  33316856129, 33318540794, 33319611764, 33320070274, 33319917543, 33319154770, 33317783137, 33315803781, 33313217848, 33310026466,
  33306230743, 33301831771, 33296830596, 33291228219, 33285025677, 33278224043, 33270824262, 33262827234, 33254233950, 33245045356,
  33235262406, 33224886176, 33213917527, 33202357272, 33190206235, 33177465278, 33164135186, 33150216726, 33135710646, 33120617675,
  33104938523, 33088673911, 33071824540, 33054391063, 33036374113, 33017774334, 32998592351, 32978828831, 32958484360, 32937559408,
  32916054490, 32893970101, 32871307263, 32848065973, 32824246697, 32799849881, 32774875951, 32749325312, 32723198348, 32696495422,
  32669216876, 32641362997, 32612934086, 32583930420, 32554352257, 32524199832, 32493473358, 32462172990, 32430298897, 32397851225,
  32364830098, 32331235617, 32297067821, 32262326765, 32227012480, 32191124973, 32154664227, 32117630200, 32080022826, 32041842015,
  32003087610, 31963759469, 31923857426, 31883381288, 31842330835, 31800705821, 31758506486, 31715733469, 31672386344, 31628464744,
  31583968186, 31538896157, 31493248204, 31447023754, 31400222203, 31352843471, 31304886888, 31256351752, 31207237326, 31157542842,
  31107267497, 31056410453, 31004970939, 30952948045, 30900340826, 30847148300, 30793369551, 30739003519, 30684049105, 30628505278,
  30572370856, 30515644952, 30458326409, 30400413912, 30341906101, 30282801570, 30223098864, 30162796604, 30101893236, 30040387156,
  29978276707, 29915560179, 29852235937, 29788302157, 29723756957, 29658598393, 29592824660, 29526433794, 29459423459, 29391791569,
  29323535897, 29254654011, 29185143645, 29115002193, 29044227272, 28972816077, 28900765945, 28828074058, 28754737494, 28680753253,
  28606118213, 28530829119, 28454882626, 28378275268, 28301003458, 28223063489, 28144451487, 28065163578, 27985195585, 27904543170,
  27823201823, 27741166852, 27658433368, 27574996277, 27490850261, 27405989765, 27320408978, 27234101881, 27147062068, 27059282808,
  26970757016, 26881477219, 26791435513, 26700623522, 26609032341, 26516652497, 26423473802, 26329485302, 26234675153, 26139030466,
  26042537117, 25945179465, 25846939998, 25747798806, 25647731934, 25547278992, 25446438249, 25345207965, 25243647979, 25141785537,
  25039526218, 24936868219, 24833805451, 24730340339, 24626471024, 24522195626, 24417512244, 24312414571, 24206905058, 24100981744,
  23994642648, 23887885768, 23780704558, 23673092389, 23565056303, 23456603427, 23347713150, 23238378613, 23128616363, 23018419509,
  22907790590, 22796751295, 22685265849, 22573327108, 22460937564, 22348104644, 22234816143, 22121069631, 22006862640, 21892192692,
  21777057267, 21661458920, 21545395101, 21428858057, 21311845132, 21194358914, 21076396715, 20957966454, 20839054750, 20719642615,
  20599737989, 20479337987, 20358533303, 20237149633, 20115267260, 19992883169, 19869994305, 19746597569, 19622689820, 19498267873,
  19373328499, 19247862519, 19121872518, 18995355124, 18868306916, 18740724424, 18612604124, 18483936250, 18354723372, 18224961804,
  18094647817, 17963777598, 17832340822, 17700340044, 17567771295, 17434630516, 17300913594, 17166616349, 17031734533, 16896263826,
  16760192909, 16623524250, 16486253306, 16348375453, 16209885986, 16070780118, 15931140750, 15791036255, 15650285289, 15508897458,
  15366852477, 15224144841, 15080784330, 14936749849, 14792035599, 14646730691, 14500733924, 14354039111, 14206639969, 14058530053,
  13909702800, 13760151525, 13609886517, 13458883606, 13307135662, 13154635359, 13001393244, 12847383628, 12692598711, 12537049192,
  12380708123, 12223624686, 12065752012, 11907061834, 11747545136, 11587192628, 11425994801, 11263962753, 11101065560, 10937292927,
  10772634299, 10607078782, 10440637672, 10273276939, 10104984711, 9935748782, 9765590877, 9594481828, 9422356232, 9249254618,
  9075150493, 8900006720, 8723849136, 8546617557, 8368347382, 8188964189, 8008489152, 7826893450, 7644156230, 7460261549,
  7275185101, 7088901371, 6901391424, 6712631585, 6522597312, 6331264833, 6138601788, 5944604088, 5749216346, 5552406671,
  5354141439, 5154384844, 4953098614, 4750242883, 4545774004, 4339646449, 4131810767, 3922225385, 3710818299, 3497527553,
  3282285939, 3065019731, 2845648003, 2624082054, 2400222997, 2173964882, 1945176136, 1713715197, 1479419196, 1242097523,
  1001526226, 757431495, 509477970, 257238023, 0]

private def c172_m0 : List Nat :=
[0, 197486243, 394380563, 590682947, 786393380, 981511849, 1176038340, 1369972840, 1563315336, 1756065815,
  1948224265, 2139790674, 2330765031, 2521147324, 2710937543, 2900135678, 3088741719, 3276755656, 3464177481, 3651007186,
  3837244763, 4022890205, 4207943506, 4392404659, 4576273660, 4759550503, 4942235185, 5124327702, 5305828051, 5486736231,
  5667052239, 5846776075, 6025907739, 6204447231, 6382394552, 6559749704, 6736512690, 6912683513, 7088262177, 7263248687,
  7437643048, 7611445266, 7784655347, 7957273299, 8129299130, 8300732849, 8471574466, 8641823990, 8811481432, 8980546804,
  9149020118, 9316901386, 9484190622, 9650887840, 9816993054, 9982506280, 10147427533, 10311756830, 10475494188, 10638639624,
  10801193156, 10963154803, 11124524584, 11285302518, 11445488626, 11605082928, 11764085446, 11922496200, 12080315213, 12237542507,
  12394178106, 12550222032, 12705674308, 12860534959, 13014804008, 13168481480, 13321567400, 13474061792, 13625964682, 13777276094,
  13927996054, 14078124587, 14227661719, 14376607474, 14524961879, 14672724958, 14819896736, 14966477239, 15112466491, 15257864517,
  15402671342, 15546886989, 15690511482, 15833544845, 15975987100, 16117838270, 16259098377, 16399767441, 16539845484, 16679332526,
  16818228585, 16956533680, 17094247829, 17231371049, 17367903355, 17503844761, 17639195282, 17773954929, 17908123714, 18041701647,
  18174688737, 18307084990, 18438890412, 18570105008, 18700728779, 18830761726, 18960203848, 19089055142, 19217315603, 19344985224,
  19472063996, 19598551907, 19724448943, 19849755088, 19974470322, 20098594624, 20222127970, 20345070332, 20467421680, 20589181980,
  20710351196, 20830929287, 20950916209, 21070311915, 21189116353, 21307329468, 21424951200, 21541981484, 21658420252, 21774267430,
  21889522939, 22004186695, 22118258608, 22231738583, 22344626518, 22456922305, 22568625829, 22679736969, 22790255594, 22900181567,
  23009514741, 23118254960, 23226402077, 23333955953, 23440916459, 23547283473, 23653056884, 23758236592, 23862822505, 23966814538,
  24070212614, 24173016664, 24275226624, 24376842440, 24477864062, 24578291449, 24678124566, 24777363383, 24876007879, 24974058037,
  25071513847, 25168375304, 25264642410, 25360315172, 25455393602, 25549877718, 25643767543, 25737063104, 25829764435, 25921871574,
  26013384565, 26104303456, 26194628298, 26284359149, 26373496068, 26462039121, 26549988375, 26637343902, 26724105778, 26810274081,
  26895848894, 26980830302, 27065218393, 27149013259, 27232214995, 27314823697, 27396839466, 27478262404, 27559092615, 27639330205,
  27718975286, 27798027969, 27876488366, 27954356591, 28031632760, 28108316991, 28184409402, 28259910114, 28334819247, 28409136924,
  28482863267, 28555998400, 28628542447, 28700495533, 28771857783, 28842629321, 28912810273, 28982400764, 29051400918, 29119810861,
  29187630716, 29254860607, 29321500656, 29387550985, 29453011715, 29517882966, 29582164857, 29645857505, 29708961025, 29771475532,
  29833401137, 29894737951, 29955486082, 30015645636, 30075216719, 30134199441, 30192593908, 30250400224, 30307618489, 30364248799,
  30420291247, 30475745921, 30530612907, 30584892288, 30638584144, 30691688549, 30744205573, 30796135280, 30847477730, 30898232978,
  30948401073, 30997982058, 31046975972, 31095382846, 31143202707, 31190435574, 31237081461, 31283140375, 31328612315, 31373497277,
  31417795249, 31461506211, 31504630136, 31547166988, 31589116724, 31630479291, 31671254629, 31711442669, 31751043332, 31790056529,
  31828482163, 31866320127, 31903570302, 31940232560, 31976306763, 32011792761, 32046690393, 32080999486, 32114719855, 32147851301,
  32180393615, 32212346572, 32243709936, 32274483455, 32304666863, 32334259880, 32363262210, 32391673541, 32419493545, 32446721877,
  32473358175, 32499402058, 32524853127, 32549710963, 32573975129, 32597645165, 32620720592, 32643200907, 32665085585, 32686374076,
  32707065805, 32727160170, 32746656543, 32765554267, 32783852655, 32801550988, 32818648516, 32835144454, 32851037979, 32866328230,
  32881014306, 32895095263, 32908570109, 32921437805, 32933697258, 32945347317, 32956386771, 32966814340, 32976628671, 32985828327,
  32994411778, 33002377389, 33009723395, 33016451163, 33022562043, 33028057367, 33032938450, 33037206945, 33040864656, 33043912826,
  33046352681, 33048185405, 33049412188, 33050034203, 33050052605, 33049468532, 33048283077, 33046497343, 33044112414, 33041129356,
  33037549218, 33033373004, 33028601674, 33023236223, 33017277683, 33010726958, 33003584909, 32995852487, 32987530597, 32978620155,
  32969122196, 32959037543, 32948366971, 32937111265, 32925271250, 32912847674, 32899841267, 32886252740, 32872082787, 32857332081,
  32842001307, 32826091132, 32809602173, 32792535028, 32774890307, 32756668601, 32737870543, 32718496685, 32698547465, 32678023365,
  32656924847, 32635252898, 32613007485, 32590189043, 32566797987, 32542834712, 32518299591, 32493192978, 32467515206, 32441266588,
  32414447381, 32387057855, 32359098260, 32330568824, 32301469754, 32271801236, 32241563396, 32210756375, 32179380293, 32147435247,
  32114921310, 32081838496, 32048186834, 32013966328, 31979176960, 31943818688, 31907891445, 31871395141, 31834329660, 31796694822,
  31758490462, 31719716389, 31680372388, 31640458215, 31599973602, 31558918764, 31517294312, 31475099799, 31432334836, 31388998920,
  31345091517, 31300612154, 31255560238, 31209935146, 31163736776, 31116964439, 31069617413, 31021694945, 30973196248, 30924120501,
  30874466850, 30824234505, 30773422540, 30722029994, 30670055868, 30617499231, 30564359007, 30510634081, 30456323408, 30401425791,
  30345940326, 30289865842, 30233201011, 30175944460, 30118094770, 30059650475, 30000610181, 29940972324, 29880735288, 29819897406,
  29758456956, 29696412293, 29633761583, 29570502934, 29506634394, 29442154149, 29377060225, 29311350279, 29245022219, 29178073810,
  29110502614, 29042306358, 28973482431, 28904028445, 28833941591, 28763219202, 28691858456, 28619856428, 28547210118, 28473916400,
  28399972019, 28325373629, 28250117766, 28174200842, 28097619153, 28020368829, 27942445997, 27863846485, 27784565961, 27704599921,
  27623943680, 27542592358, 27460540871, 27377783911, 27294315936, 27210131149, 27125223544, 27039586733, 26953214004, 26866098293,
  26778232149, 26689607694, 26600216579, 26510049929, 26419098306, 26327351560, 26234798778, 26141428164, 26047226881, 25952180865,
  25856274543, 25759490481, 25661808862, 25563205845, 25464218464, 25364845013, 25265083761, 25164932968, 25064452473, 24963669522,
  24862489694, 24760911186, 24658927909, 24556542288, 24453752464, 24350556557, 24246952666, 24142934484, 24038504462, 23933660639,
  23828401034, 23722723645, 23616621926, 23510089248, 23403132653, 23295759268, 23187948482, 23079693436, 22971010677, 22861893314,
  22752343886, 22642384082, 22531978127, 22421118877, 22309808824, 22198055395, 22085846385, 21973179364, 21860051864, 21746461407,
  21632405473, 21517886617, 21402902289, 21287444736, 21171511302, 21055104575, 20938221867, 20820871097, 20703038884, 20584706240,
  20465881105, 20346560594, 20226835401, 20106531222, 19985728340, 19864423740, 19742614367, 19620297122, 19497468864, 19374126408,
  19250266525, 19125880036, 19000969526, 18875531623, 18749562906, 18623059905, 18496019096, 18368430713, 18240297326, 18111615249,
  17982380753, 17852590025, 17722232740, 17591311453, 17459822195, 17327760907, 17195123476, 17061905722, 16928103397, 16793712181,
  16658720755, 16523131587, 16386940134, 16250141772, 16112731796, 15974705419, 15836145542, 15697120538, 15557449063, 15417140723,
  15276175233, 15134547088, 14992266068, 14849311078, 14705676319, 14561450902, 14416533626, 14270918304, 14124598653, 13977568228,
  13829820466, 13681348682, 13532163165, 13382239745, 13231571292, 13080150480, 12927987856, 12775057731, 12621352305, 12466882277,
  12311620699, 12155616753, 11998823570, 11841212883, 11682775676, 11523502659, 11363384323, 11202431766, 11040614064, 10877920922,
  10714341785, 10549865759, 10384504140, 10218222898, 10051010161, 9882853723, 9713775309, 9543745751, 9372699646, 9200677523,
  9027652889, 8853588607, 8678510514, 8502358426, 8325167742, 8146864040, 7967468494, 7786952283, 7605294554, 7422479364,
  7238482407, 7053278168, 6866847712, 6679167364, 6490212582, 6299959594, 6108376040, 5915457831, 5721149580, 5525419396,
  5328233655, 5129556551, 4929349812, 4727573572, 4524184184, 4319136120, 4112379929, 3903874038, 3693546443, 3481335188,
  3267173065, 3050986348, 2832694111, 2612207653, 2389428087, 2164249463, 1936540208, 1706158760, 1472942250, 1236700068,
  997208262, 754193022, 507318988, 256158532, 0]

private def c172_out : List Nat :=
[0, 197481002, 394370096, 590667268, 786372503, 981485788, 1176007110, 1369936455, 1563273810, 1756019163,
  1948172502, 2139733815, 2330703090, 2521080317, 2710865484, 2900058582, 3088659601, 3276668532, 3464085367, 3650910097,
  3837142714, 4022783212, 4207831584, 4392287825, 4576151929, 4759423891, 4942103708, 5124191376, 5305686892, 5486590255,
  5666901463, 5846620515, 6025747411, 6204282151, 6382224737, 6559575171, 6736333456, 6912499594, 7088073590, 7263055449,
  7437445175, 7611242775, 7784448256, 7957061625, 8129082891, 8300512062, 8471349147, 8641594157, 8811247103, 8980307996,
  9148776848, 9316653672, 9483938482, 9650631291, 9816732115, 9982240968, 10147157866, 10311482826, 10475215865, 10638357000,
  10800906250, 10962863633, 11124229168, 11285002875, 11445184774, 11604774885, 11763773230, 11922179830, 12079994708, 12237217886,
  12393849386, 12549889232, 12705337447, 12860194056, 13014459082, 13168132550, 13321214484, 13473704910, 13625603852, 13776911336,
  13927627387, 14077752030, 14227285291, 14376227195, 14524577767, 14672337033, 14819505018, 14966081746, 15112067243, 15257461534,
  15402264643, 15546476594, 15690097410, 15833127115, 15975565732, 16117413284, 16258669792, 16399335278, 16539409762, 16678893264,
  16817785804, 16956087400, 17093798070, 17230917830, 17367446696, 17503384683, 17638731804, 17773488072, 17907653498, 18041228092,
  18174211862, 18306604816, 18438406959, 18569618296, 18700238828, 18830268557, 18959707481, 19088555598, 19216812902, 19344479386,
  19471555041, 19598039855, 19723933815, 19849236904, 19973949103, 20098070391, 20221600743, 20344540132, 20466888527, 20588645895,
  20709812199, 20830387399, 20950371451, 21069764307, 21188565916, 21306776222, 21424395165, 21541422681, 21657858702, 21773703153,
  21888955956, 22003617027, 22117686276, 22231163607, 22344048919, 22456342104, 22568043047, 22679151626, 22789667711, 22899591165,
  23008921841, 23117659583, 23225804243, 23333355684, 23440313775, 23546678395, 23652449433, 23757626789, 23862210371, 23966200094,
  24069595881, 24172397662, 24274605374, 24376218963, 24477238379, 24577663581, 24677494533, 24776731207, 24875373580, 24973421636,
  25070875365, 25167734762, 25263999829, 25359670572, 25454747004, 25549229143, 25643117011, 25736410636, 25829110052, 25921215297,
  26012726415, 26103643453, 26193966464, 26283695503, 26372830632, 26461371915, 26549319420, 26636673219, 26723433387, 26809600003,
  26895173149, 26980152911, 27064539377, 27148332638, 27231532789, 27314139927, 27396154152, 27477575567, 27558404275, 27638640383,
  27718284002, 27797335243, 27875794219, 27953661043, 28030935832, 28107618703, 28183709774, 28259209166, 28334117000, 28408433398,
  28482158482, 28555292376, 28627835204, 28699787091, 28771148162, 28841918541, 28912098354, 28981687726, 29050686781, 29119095645,
  29186914441, 29254143292, 29320782321, 29386831650, 29452291400, 29517161691, 29581442641, 29645134368, 29708236987, 29770750612,
  29832675355, 29894011326, 29954758633, 30014917383, 30074487682, 30133469639, 30191863361, 30249668951, 30306886509, 30363516131,
  30419557910, 30475011935, 30529878291, 30584157061, 30637848325, 30690952157, 30743468627, 30795397799, 30846739733, 30897494484,
  30947662100, 30997242626, 31046236099, 31094642551, 31142462008, 31189694491, 31236340012, 31282398578, 31327870190, 31372754842,
  31417052522, 31460763211, 31503886881, 31546423497, 31588373014, 31629735381, 31670510538, 31710698414, 31750298931, 31789312001,
  31827737526, 31865575398, 31902825500, 31939487703, 31975561868, 32011047847, 32045945477, 32080254586, 32113974988, 32147106486,
  32179648869, 32211601913, 32242965381, 32273739022, 32303922570, 32333515744, 32362518248, 32390929770, 32418749983, 32445978541,
  32472615082, 32498659225, 32524110572, 32548968703, 32573233180, 32596903545, 32619979318, 32642459996, 32664345054, 32685633941,
  32706326083, 32726420878, 32745917698, 32764815885, 32783114753, 32800813583, 32817911625, 32834408092, 32850302163, 32865592977,
  32880279632, 32894361184, 32907836642, 32920704966, 32932965062, 32944615781, 32955655911, 32966084172, 32975899211, 32985099591,
  32993683782, 33001650149, 33008996926, 33015725481, 33021837164, 33027333307, 33032215224, 33036484568, 33040143143, 33043192193,
  33045632943, 33047466577, 33048694285, 33049317240, 33049336596, 33048753492, 33047569021, 33045784285, 33043400368, 33040418337,
  33036839240, 33032664081, 33027893820, 33022529453, 33016572010, 33010022396, 33002881472, 32995150188, 32986829450, 32977920173,
  32968423393, 32958339932, 32947670565, 32936416078, 32924577295, 32912154964, 32899149815, 32885562559, 32871393889, 32856644480,
  32841315016, 32825406163, 32808918538, 32791852740, 32774209379, 32755989045, 32737192371, 32717819909, 32697872097, 32677349417,
  32656252331, 32634581826, 32612337869, 32589520895, 32566131319, 32542169534, 32517635915, 32492530816, 32466854569, 32440607487,
  32413789827, 32386401860, 32358443835, 32329915981, 32300818504, 32271151589, 32240915363, 32210109967, 32178735521, 32146792121,
  32114279841, 32081198695, 32047548711, 32013329894, 31978542225, 31943185662, 31907260139, 31870765565, 31833701824, 31796068736,
  31757866136, 31719093834, 31679751613, 31639839230, 31599356417, 31558303389, 31516680756, 31474488072, 31431724948, 31388390880,
  31344485335, 31300007839, 31254957800, 31209334594, 31163138119, 31116367686, 31069022573, 31021102027, 30972605261, 30923531454,
  30873879752, 30823649365, 30772839367, 30721448797, 30669476656, 30616922012, 30563783789, 30510060873, 30455752218, 30400856628,
  30345373198, 30289300758, 30232637980, 30175383490, 30117535869, 30059093651, 30000055442, 29940419678, 29880184743, 29819348970,
  29757910637, 29695868099, 29633219522, 29569963014, 29506096623, 29441618534, 29376526774, 29310819000, 29244493119, 29177546897,
  29109977895, 29041783840, 28972962122, 28903510352, 28833425722, 28762705564, 28691347057, 28619347275, 28546703217, 28473411759,
  28399469645, 28324873529, 28249619947, 28173705311, 28097125917, 28019877894, 27941957370, 27863360174, 27784081972, 27704118261,
  27623464356, 27542115376, 27460066238, 27377311633, 27293846020, 27209663601, 27124758371, 27039123941, 26952753599, 26865640282,
  26777776538, 26689154489, 26599765786, 26509601555, 26418652357, 26326908042, 26234357697, 26140989526, 26046790692, 25951747131,
  25855843270, 25759061675, 25661382529, 25562781991, 25463797088, 25364426116, 25264667343, 25164519029, 25064041013, 24963260541,
  24862083191, 24760507161, 24658526363, 24556143221, 24453355876, 24350162447, 24246561035, 24142545331, 24038117787, 23933276443,
  23828019316, 23722344405, 23616245165, 23509714966, 23402760850, 23295389944, 23187581637, 23079329070, 22970648790, 22861533906,
  22751986956, 22642029631, 22531626155, 22420769384, 22309461810, 22197710860, 22085504329, 21972839787, 21859714766, 21746126788,
  21632073333, 21517556955, 21402575106, 21287120032, 21171189077, 21054784829, 20937904599, 20820556308, 20702726573, 20584396408,
  20465573751, 20346255719, 20226533004, 20106231303, 19985430900, 19864128779, 19742321885, 19620007119, 19497181340, 19373841363,
  19249983959, 19125599949, 19000691918, 18875256494, 18749290256, 18622789733, 18495751403, 18368165499, 18240034590, 18111354991,
  17982122973, 17852334724, 17721979917, 17591061108, 17459574329, 17327515519, 17194880566, 17061665291, 16927865445, 16793476708,
  16658487760, 16522901071, 16386712097, 16249916214, 16112508717, 15974484819, 15835927421, 15696904896, 15557235899, 15416930038,
  15275967027, 15134341360, 14992062818, 14849110307, 14705478027, 14561255088, 14416340291, 14270727448, 14124410276, 13977382330,
  13829637047, 13681167741, 13531984703, 13382063762, 13231397787, 13079979454, 12927819309, 12774891663, 12621188716, 12466721166,
  12311462066, 12155460599, 11998669894, 11841061686, 11682626957, 11523356418, 11363240561, 11202290483, 11040475260, 10877784597,
  10714207939, 10549734391, 10384375250, 10218096486, 10050886227, 9882732268, 9713656333, 9543629253, 9372585627, 9200565983,
  9027543828, 8853482025, 8678406411, 8502256801, 8325068595, 8146767372, 7967374304, 7786860572, 7605205321, 7422392610,
  7238398131, 7053196371, 6866768394, 6679090525, 6490138221, 6299887712, 6108306637, 5915390907, 5721085134, 5525357429,
  5328174166, 5129499541, 4929295280, 4727521519, 4524134610, 4319089025, 4112335312, 3903831900, 3693506784, 3481298007,
  3267138363, 3050954125, 2832664367, 2612180388, 2389403301, 2164227155, 1936520379, 1706141410, 1472927378, 1236687675,
  997198347, 754185586, 507314031, 256156054, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 664 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 534 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106585863 107412110 1000000 tailC_130_1024 534 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 386487666709 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    386487666709 * 826247 ^ 120 ≤ 44 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 44 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 664, (runPrimalTours 664 130 1024 120 (gsInitList180 664)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 664) (b := 130) (epsP := 1024) (s_sub_b := 534) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106585863) (bp := 107412110) (p := 826247) (q := 1000000)
    (D := 1000000000) (A := 386487666709) (B := 44) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 664 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 495) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 664 170 44000 6 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 494) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 664 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 493) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 664 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 492) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 664 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 492) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 664 172 44000 15 c171_out = c172_out := by
  have ha0 : runPrimalTours 664 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 664 172 44000 15 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 664 172 44000 t c171_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 664 172 44000 14 1 c171_out).trans
        ((congrArg (runPrimalTours 664 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 664 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 664 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 197472704 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 664 W14_D_FIN W14_EPS_172 (runCone 664 w14OuterCone c172_out) = 197472704 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 197472704 D24 (3596574 * 3596574) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 664 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 664 664 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 664 664 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 664, (gsSchedUQ24_180 664 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 664 w14OuterStages = (runPrimalTours 664 172 W14_EPS_172 15 (runPrimalTours 664 171 W14_EPS_172 4 (runPrimalTours 664 170 W14_EPS_172 6 (runPrimalTours 664 169 W14_EPS_172 3 (runPrimalTours 664 130 W14_EPS_PRE 120 (gsInitList180 664)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 664 w14OuterStages = (runPrimalTours 664 172 44000 15 (runPrimalTours 664 171 44000 4 (runPrimalTours 664 170 44000 6 (runPrimalTours 664 169 44000 3 (runPrimalTours 664 130 1024 120 (gsInitList180 664)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 664, (runPrimalTours 664 169 44000 3 (runPrimalTours 664 130 1024 120 (gsInitList180 664))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 664, (runPrimalTours 664 170 44000 6 (runPrimalTours 664 169 44000 3 (runPrimalTours 664 130 1024 120 (gsInitList180 664)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h1 r hr
  have h3 : ∀ r ≤ 664, (runPrimalTours 664 171 44000 4 (runPrimalTours 664 170 44000 6 (runPrimalTours 664 169 44000 3 (runPrimalTours 664 130 1024 120 (gsInitList180 664))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 664 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 664) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 664) (le_refl 664)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 664) (le_refl 664)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 197472704 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 664 W14_D_FIN W14_EPS_172
            (runCone 664 w14OuterCone (gsSchedUQ24_180 664 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 664 W14_D_FIN W14_EPS_172 (runCone 664 w14OuterCone c172_out) := hmono_n
      _ = 197472704 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((197472704 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3596574 * 3596574 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
