import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 540` Hermite Multiplier (`gamma = 1216517 / 10000 = 121.651700`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x5 -> 171x2 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `161100200` (`gamma_exact = 121.651463 <= 121.651700`).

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
def W14_GAMMA_NUM : Nat := 1216517
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1361453632, 2717855488, 4069205568, 5415503872, 6756750400, 8092945152, 9424088128, 10750179328, 12071218752,
  13387206400, 14698142272, 16004026368, 17304858688, 18600639232, 19891368000, 21177044992, 22457670208, 23733243648, 25003765312,
  26269235200, 27529653312, 28785019648, 30035334208, 31280596992, 32520808000, 33755967232, 34986074688, 36211130368, 37431134272,
  38646086400, 39855986752, 41060835328, 42260632128, 43455377152, 44645070400, 45829711872, 47009301568, 48183839488, 49353325632,
  50517760000, 51677142592, 52831473408, 53980752448, 55124979712, 56264155200, 57398278912, 58527350848, 59651371008, 60770339392,
  61884256000, 62993120832, 64096933888, 65195695168, 66289404672, 67378062400, 68461668352, 69540222528, 70613724928, 71682175552,
  72745574400, 73803921472, 74857216768, 75905460288, 76948652032, 77986792000, 79019880192, 80047916608, 81070901248, 82088834112,
  83101715200, 84109544512, 85112322048, 86110047808, 87102721792, 88090344000, 89072914432, 90050433088, 91022899968, 91990315072,
  92952678400, 93909989952, 94862249728, 95809457728, 96751613952, 97688718400, 98620771072, 99547771968, 100469721088, 101386618432,
  102298464000, 103205257792, 104106999808, 105003690048, 105895328512, 106781915200, 107663450112, 108539933248, 109411364608, 110277744192,
  111139072000, 111995348032, 112846572288, 113692744768, 114533865472, 115369934400, 116200951552, 117026916928, 117847830528, 118663692352,
  119474502400, 120280260672, 121080967168, 121876621888, 122667224832, 123452776000, 124233275392, 125008723008, 125779118848, 126544462912,
  127304755200, 128059995712, 128810184448, 129555321408, 130295406592, 131030440000, 131760421632, 132485351488, 133205229568, 133920055872,
  134629830400, 135334553152, 136034224128, 136728843328, 137418410752, 138102926400, 138782390272, 139456802368, 140126162688, 140790471232,
  141449728000, 142103932992, 142753086208, 143397187648, 144036237312, 144670235200, 145299181312, 145923075648, 146541918208, 147155708992,
  147764448000, 148368135232, 148966770688, 149560354368, 150148886272, 150732366400, 151310794752, 151884171328, 152452496128, 153015769152,
  153573990400, 154127159872, 154675277568, 155218343488, 155756357632, 156289320000, 156817230592, 157340089408, 157857896448, 158370651712,
  158878355200, 159381006912, 159878606848, 160371155008, 160858651392, 161341096000, 161818488832, 162290829888, 162758119168, 163220356672,
  163677542400, 164129676352, 164576758528, 165018788928, 165455767552, 165887694400, 166314569472, 166736392768, 167153164288, 167564884032,
  167971552000, 168373168192, 168769732608, 169161245248, 169547706112, 169929115200, 170305472512, 170676778048, 171043031808, 171404233792,
  171760384000, 172111482432, 172457529088, 172798523968, 173134467072, 173465358400, 173791197952, 174111985728, 174427721728, 174738405952,
  175044038400, 175344619072, 175640147968, 175930625088, 176216050432, 176496424000, 176771745792, 177042015808, 177307234048, 177567400512,
  177822515200, 178072578112, 178317589248, 178557548608, 178792456192, 179022312000, 179247116032, 179466868288, 179681568768, 179891217472,
  180095814400, 180295359552, 180489852928, 180679294528, 180863684352, 181043022400, 181217308672, 181386543168, 181550725888, 181709856832,
  181863936000, 182012963392, 182156939008, 182295862848, 182429734912, 182558555200, 182682323712, 182801040448, 182914705408, 183023318592,
  183126880000, 183225389632, 183318847488, 183407253568, 183490607872, 183568910400, 183642161152, 183710360128, 183773507328, 183831602752,
  183884646400, 183932638272, 183975578368, 184013466688, 184046303232, 184074088000, 184096820992, 184114502208, 184127131648, 184134709312,
  184137235200, 184134709312, 184127131648, 184114502208, 184096820992, 184074088000, 184046303232, 184013466688, 183975578368, 183932638272,
  183884646400, 183831602752, 183773507328, 183710360128, 183642161152, 183568910400, 183490607872, 183407253568, 183318847488, 183225389632,
  183126880000, 183023318592, 182914705408, 182801040448, 182682323712, 182558555200, 182429734912, 182295862848, 182156939008, 182012963392,
  181863936000, 181709856832, 181550725888, 181386543168, 181217308672, 181043022400, 180863684352, 180679294528, 180489852928, 180295359552,
  180095814400, 179891217472, 179681568768, 179466868288, 179247116032, 179022312000, 178792456192, 178557548608, 178317589248, 178072578112,
  177822515200, 177567400512, 177307234048, 177042015808, 176771745792, 176496424000, 176216050432, 175930625088, 175640147968, 175344619072,
  175044038400, 174738405952, 174427721728, 174111985728, 173791197952, 173465358400, 173134467072, 172798523968, 172457529088, 172111482432,
  171760384000, 171404233792, 171043031808, 170676778048, 170305472512, 169929115200, 169547706112, 169161245248, 168769732608, 168373168192,
  167971552000, 167564884032, 167153164288, 166736392768, 166314569472, 165887694400, 165455767552, 165018788928, 164576758528, 164129676352,
  163677542400, 163220356672, 162758119168, 162290829888, 161818488832, 161341096000, 160858651392, 160371155008, 159878606848, 159381006912,
  158878355200, 158370651712, 157857896448, 157340089408, 156817230592, 156289320000, 155756357632, 155218343488, 154675277568, 154127159872,
  153573990400, 153015769152, 152452496128, 151884171328, 151310794752, 150732366400, 150148886272, 149560354368, 148966770688, 148368135232,
  147764448000, 147155708992, 146541918208, 145923075648, 145299181312, 144670235200, 144036237312, 143397187648, 142753086208, 142103932992,
  141449728000, 140790471232, 140126162688, 139456802368, 138782390272, 138102926400, 137418410752, 136728843328, 136034224128, 135334553152,
  134629830400, 133920055872, 133205229568, 132485351488, 131760421632, 131030440000, 130295406592, 129555321408, 128810184448, 128059995712,
  127304755200, 126544462912, 125779118848, 125008723008, 124233275392, 123452776000, 122667224832, 121876621888, 121080967168, 120280260672,
  119474502400, 118663692352, 117847830528, 117026916928, 116200951552, 115369934400, 114533865472, 113692744768, 112846572288, 111995348032,
  111139072000, 110277744192, 109411364608, 108539933248, 107663450112, 106781915200, 105895328512, 105003690048, 104106999808, 103205257792,
  102298464000, 101386618432, 100469721088, 99547771968, 98620771072, 97688718400, 96751613952, 95809457728, 94862249728, 93909989952,
  92952678400, 91990315072, 91022899968, 90050433088, 89072914432, 88090344000, 87102721792, 86110047808, 85112322048, 84109544512,
  83101715200, 82088834112, 81070901248, 80047916608, 79019880192, 77986792000, 76948652032, 75905460288, 74857216768, 73803921472,
  72745574400, 71682175552, 70613724928, 69540222528, 68461668352, 67378062400, 66289404672, 65195695168, 64096933888, 62993120832,
  61884256000, 60770339392, 59651371008, 58527350848, 57398278912, 56264155200, 55124979712, 53980752448, 52831473408, 51677142592,
  50517760000, 49353325632, 48183839488, 47009301568, 45829711872, 44645070400, 43455377152, 42260632128, 41060835328, 39855986752,
  38646086400, 37431134272, 36211130368, 34986074688, 33755967232, 32520808000, 31280596992, 30035334208, 28785019648, 27529653312,
  26269235200, 25003765312, 23733243648, 22457670208, 21177044992, 19891368000, 18600639232, 17304858688, 16004026368, 14698142272,
  13387206400, 12071218752, 10750179328, 9424088128, 8092945152, 6756750400, 5415503872, 4069205568, 2717855488, 1361453632,
  0]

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
[0, 194962921, 389206504, 582730756, 775535684, 967621293, 1158987590, 1349634580, 1539562268, 1728770658,
  1917259755, 2105029561, 2292080079, 2478411310, 2664023255, 2848915914, 3033089286, 3216543369, 3399278160, 3581293654,
  3762589846, 3943166729, 4123024293, 4302162529, 4480581425, 4658280966, 4835261138, 5011521925, 5187063309, 5361885271,
  5535987791, 5709370850, 5882034427, 6053978500, 6225203047, 6395708046, 6565493475, 6734559311, 6902905532, 7070532115,
  7237439038, 7403626280, 7569093819, 7733841633, 7897869702, 8061178006, 8223766526, 8385635243, 8546784139, 8707213198,
  8866922403, 9025911740, 9184181194, 9341730752, 9498560403, 9654670135, 9810059940, 9964729809, 10118679735, 10271909712,
  10424419736, 10576209803, 10727279912, 10877630063, 11027260257, 11176170496, 11324360785, 11471831129, 11618581535, 11764612012,
  11909922570, 12054513221, 12198383978, 12341534855, 12483965869, 12625677037, 12766668379, 12906939915, 13046491666, 13185323656,
  13323435910, 13460828453, 13597501313, 13733454518, 13868688097, 14003202081, 14136996501, 14270071390, 14402426782, 14534062711,
  14664979212, 14795176321, 14924654076, 15053412513, 15181451671, 15308771589, 15435372305, 15561253859, 15686416290, 15810859639,
  15934583945, 16057589248, 16179875588, 16301443005, 16422291537, 16542421224, 16661832105, 16780524217, 16898497597, 17015752281,
  17132288305, 17248105702, 17363204506, 17477584748, 17591246458, 17704189665, 17816414395, 17927920672, 18038708519, 18148777956,
  18258129001, 18366761669, 18474675972, 18581871919, 18688349516, 18794108766, 18899149668, 19003472217, 19107076403, 19209962214,
  19312129632, 19413578634, 19514309192, 19614321274, 19713614840, 19812189846, 19910046240, 20007183965, 20103602956, 20199303141,
  20294284440, 20388546764, 20482090017, 20574914092, 20667018874, 20758404236, 20849070040, 20939016138, 21028242369, 21116748558,
  21204534516, 21291600039, 21377944907, 21463568882, 21548471743, 21632653288, 21716113333, 21798851709, 21880868264, 21962162861,
  22042735385, 22122585730, 22201713805, 22280119534, 22357802854, 22434763718, 22511002090, 22586517947, 22661311280, 22735382091,
  22808730394, 22881356213, 22953259585, 23024440556, 23094899183, 23164635532, 23233649680, 23301941711, 23369511719, 23436359806,
  23502486082, 23567890665, 23632573679, 23696535256, 23759775534, 23822294658, 23884092778, 23945170051, 24005526637, 24065162702,
  24124078416, 24182273953, 24239749491, 24296505212, 24352541306, 24407857974, 24462455420, 24516333848, 24569493465, 24621934475,
  24673657086, 24724661503, 24774947931, 24824516580, 24873367658, 24921501371, 24968917923, 25015617514, 25061600342, 25106866601,
  25151416483, 25195250175, 25238367861, 25280769718, 25322455920, 25363426634, 25403682023, 25443222244, 25482047446, 25520157775,
  25557553370, 25594234362, 25630200874, 25665453019, 25699990902, 25733814617, 25766924250, 25799319875, 25831001554, 25861969340,
  25892223272, 25921763378, 25950589672, 25978702155, 26006100815, 26032785626, 26058756546, 26084013516, 26108556463, 26132385295,
  26155499903, 26177900160, 26199585920, 26220557017, 26240813266, 26260354459, 26279180367, 26297290738, 26314685297, 26331363744,
  26347325753, 26362570972, 26377099022, 26390909494, 26404001951, 26416375924, 26428030914, 26438966386, 26449181771, 26458676463,
  26467449817, 26475501149, 26482829731, 26489434793, 26495315517, 26500471038, 26504900440, 26508602751, 26511576942, 26513821925,
  26515336546, 26516119582, 26516169737, 26515485637, 26514065823, 26511908743, 26509012747, 26505376073, 26500996840, 26495873030,
  26490002475, 26483382830, 26476011540, 26467890728, 26459022562, 26449409091, 26439052200, 26427953822, 26416115853, 26403540872,
  26390230098, 26376185356, 26361408437, 26345901092, 26329665036, 26312701946, 26295013462, 26276601187, 26257466641, 26237611352,
  26217036810, 26195744467, 26173735738, 26151012000, 26127574544, 26103424670, 26078563641, 26052992682, 26026712978, 25999725626,
  25972031734, 25943632371, 25914528567, 25884721312, 25854211557, 25823000213, 25791088149, 25758476143, 25725164984, 25691155420,
  25656448160, 25621043868, 25584943169, 25548147320, 25510658094, 25472475855, 25433601040, 25394033924, 25353774740, 25312823793,
  25271181224, 25228847128, 25185822285, 25142106691, 25097700294, 25052602994, 25006814643, 24960335043, 24913163947, 24865301187,
  24816746413, 24767499222, 24717559157, 24666925846, 24615598723, 24563577167, 24510860642, 24457448411, 24403340120, 24348535057,
  24293032299, 24236830861, 24179929693, 24122327681, 24064023804, 24005016813, 23945305387, 23884888136, 23823763597, 23761930404,
  23699386941, 23636131512, 23572162341, 23507477834, 23442076183, 23375955093, 23309112596, 23241546538, 23173254495, 23104234261,
  23034483183, 22963998902, 22892778505, 22820819264, 22748118250, 22674672397, 22600478541, 22525533354, 22449833339, 22373374880,
  22296154207, 22218167390, 22139410347, 22059878780, 21979568391, 21898474492, 21816592184, 21733916348, 21650441630, 21566162423,
  21481072858, 21395166775, 21308437712, 21220878878, 21132483215, 21043243167, 20953150759, 20862197564, 20770374653, 20677672545,
  20584081152, 20489589706, 20394186709, 20297859743, 20200595401, 20102379134, 20003195044, 19903025645, 19801851496, 19699650753,
  19596398505, 19492065056, 19387255958, 19281979134, 19176221205, 19069963187, 18963213021, 18855967826, 18748318298, 18640090136,
  18531363627, 18422135758, 18312403477, 18202163689, 18091413255, 17980148993, 17868367678, 17756060134, 17643228949, 17529870755,
  17415982134, 17301559619, 17186599691, 17071092587, 16955040880, 16838440889, 16721288888, 16603581069, 16485307109, 16366469569,
  16247064483, 16127087797, 16006535402, 15885403123, 15763686716, 15641381866, 15518477258, 15394975365, 15270871649, 15146161491,
  15020840191, 14894902968, 14768432728, 14641497849, 14513916993, 14385699772, 14256825907, 14127289898, 13997101531, 13866239719,
  13734698669, 13602567497, 13469745011, 13336225030, 13202001278, 13067067317, 12931416592, 12795042426, 12657955116, 12520130499,
  12381561454, 12242240665, 12102178687, 11961349839, 11819746332, 11677378874, 11534220527, 11390320484, 11245631886, 11100126477,
  10953795252, 10806628933, 10658618024, 10509773635, 10360064855, 10209481402, 10058012736, 9905647976, 9752398434, 9598230096,
  9443131105, 9287089273, 9130126342, 8972213162, 8813284350, 8653380454, 8492475002, 8330530879, 8167573944, 8003544037,
  7838476582, 7672297184, 7505027044, 7336637370, 7167107339, 6996421041, 6824554203, 6651481348, 6477183579, 6301637261,
  6124817894, 5946701754, 5767256530, 5586478186, 5404311391, 5220724316, 5035683403, 4849152918, 4661094666, 4471468867,
  4280231967, 4087338539, 3892739245, 3696392639, 3498226857, 3298180101, 3096185342, 2892169059, 2686050561, 2477741424,
  2267143086, 2054149987, 1838631032, 1620445256, 1399430557, 1175397349, 948123111, 717336183, 482704787, 243808456,
  0]

private def eVec130 : List Nat :=
[0, 8417790, 16809962, 25176294, 33516564, 41830553, 50118041, 58378813, 66612653, 74819346,
  82998683, 91150451, 99274441, 107370448, 115438264, 123477686, 131488512, 139470539, 147423569, 155347404,
  163241847, 171106704, 178941782, 186746889, 194521835, 202266432, 209980492, 217663832, 225316267, 232937615,
  240527697, 248086332, 255613345, 263108560, 270571804, 278002903, 285401689, 292767992, 300101646, 307402485,
  314670345, 321905065, 329106485, 336274447, 343408793, 350509369, 357576021, 364608599, 371606952, 378570932,
  385500393, 392395190, 399255182, 406080226, 412870183, 419624917, 426344290, 433028169, 439676422, 446288918,
  452865528, 459406125, 465910584, 472378781, 478810594, 485205904, 491564591, 497886540, 504171634, 510419762,
  516630811, 522804671, 528941236, 535040398, 541102052, 547126097, 553112430, 559060952, 564971566, 570844175,
  576678685, 582475004, 588233039, 593952702, 599633905, 605276562, 610880589, 616445902, 621972422, 627460067,
  632908761, 638318428, 643688992, 649020381, 654312524, 659565351, 664778793, 669952784, 675087260, 680182156,
  685237412, 690252966, 695228760, 700164737, 705060842, 709917020, 714733218, 719509387, 724245476, 728941437,
  733597224, 738212791, 742788096, 747323097, 751817751, 756272022, 760685870, 765059260, 769392157, 773684527,
  777936338, 782147561, 786318165, 790448123, 794537409, 798585998, 802593865, 806560989, 810487349, 814372925,
  818217699, 822021654, 825784774, 829507046, 833188455, 836828990, 840428642, 843987400, 847505256, 850982205,
  854418241, 857813358, 861167555, 864480830, 867753182, 870984612, 874175121, 877324713, 880433392, 883501163,
  886528033, 889514010, 892459101, 895363317, 898226671, 901049177, 903830851, 906571712, 909271781, 911931081,
  914549637, 917127476, 919664628, 922161123, 924616994, 927032276, 929407006, 931741223, 934034966, 936288278,
  938501204, 940673787, 942806077, 944898121, 946949971, 948961678, 950933297, 952864882, 954756490, 956608181,
  958420013, 960192049, 961924349, 963616980, 965270005, 966883492, 968457509, 969992126, 971487412, 972943440,
  974360283, 975738015, 977076712, 978376450, 979637307, 980859362, 982042695, 983187387, 984293520, 985361177,
  986390442, 987381401, 988334139, 989248743, 990125301, 990963902, 991764636, 992527593, 993252865, 993940544,
  994590723, 995203496, 995778957, 996317202, 996818326, 997282428, 997709604, 998099952, 998453572, 998770563,
  999051025, 999295059, 999502767, 999674250, 999809612, 999908955, 999972383, 1000000000, 999991911, 999948222,
  999869039, 999754466, 999604612, 999419584, 999199488, 998944434, 998654529, 998329882, 997970604, 997576802,
  997148588, 996686071, 996189363, 995658574, 995093816, 994495200, 993862839, 993196843, 992497327, 991764402,
  990998182, 990198779, 989366308, 988500881, 987602614, 986671619, 985708011, 984711905, 983683414, 982622655,
  981529742, 980404789, 979247913, 978059228, 976838849, 975586893, 974303475, 972988711, 971642716, 970265607,
  968857499, 967418508, 965948750, 964448342, 962917400, 961356039, 959764376, 958142528, 956490609, 954808737,
  953097028, 951355598, 949584562, 947784149, 945954585, 944096094, 942208898, 940293219, 938349274, 936377283,
  934377460, 932350020, 930295174, 928213135, 926104110, 923968309, 921805935, 919617195, 917402291, 915161423,
  912894793, 910602597, 908285033, 905942296, 903574579, 901182075, 898764974, 896323465, 893857737, 891367975,
  888854364, 886317088, 883756330, 881172268, 878565083, 875934953, 873282054, 870606562, 867908649, 865188489,
  862446252, 859682109, 856896228, 854088777, 851259920, 848409823, 845538649, 842646561, 839733718, 836800282,
  833846410, 830872259, 827877986, 824863745, 821829689, 818775972, 815702745, 812610157, 809498357, 806367494,
  803217713, 800049161, 796861982, 793656319, 790432315, 787190109, 783929843, 780651656, 777355684, 774042066,
  770710936, 767362429, 763996680, 760613821, 757213982, 753797296, 750363891, 746913897, 743447440, 739964648,
  736465645, 732950558, 729419508, 725872621, 722310016, 718731815, 715138138, 711529105, 707904832, 704265438,
  700611038, 696941749, 693257684, 689558957, 685845682, 682117969, 678375931, 674619677, 670849316, 667064958,
  663266709, 659454677, 655628968, 651789687, 647936937, 644070824, 640191450, 636298916, 632393324, 628474774,
  624543366, 620599200, 616642372, 612672981, 608691123, 604696894, 600690390, 596671703, 592640930, 588598161,
  584543490, 580477008, 576398806, 572308975, 568207603, 564094779, 559970591, 555835128, 551688475, 547530719,
  543361945, 539182238, 535002531, 530822824, 526643117, 522463410, 518283703, 514103996, 509924289, 505744582,
  501564875, 497385168, 493205461, 489025754, 484846047, 480666340, 476486633, 472306926, 468127219, 463947512,
  459767805, 455588098, 451408391, 447228684, 443048977, 438869270, 434689563, 430509856, 426330149, 422150442,
  417970735, 413791028, 409611321, 405431614, 401251907, 397072200, 392892493, 388712786, 384533079, 380353372,
  376173665, 371993958, 367814251, 363634544, 359454837, 355275130, 351095423, 346915716, 342736009, 338556302,
  334376595, 330196888, 326017181, 321837474, 317657767, 313478060, 309298353, 305118646, 300938939, 296759232,
  292579525, 288399818, 284220111, 280040404, 275860697, 271680990, 267501283, 263321576, 259141869, 254962162,
  250782455, 246602748, 242423041, 238243334, 234063627, 229883920, 225704213, 221524506, 217344799, 213165092,
  208985385, 204805678, 200625971, 196446264, 192266557, 188086850, 183907143, 179727436, 175547729, 171368022,
  167188315, 163008608, 158828901, 154649194, 150469487, 146289780, 142110072, 137930364, 133750656, 129570948,
  125391240, 121211532, 117031824, 112852116, 108672408, 104492700, 100312992, 96133284, 91953576, 87773868,
  83594160, 79414452, 75234744, 71055036, 66875328, 62695620, 58515912, 54336204, 50156496, 45976788,
  41797080, 37617372, 33437664, 29257956, 25078248, 20898540, 16718832, 12539124, 8359416, 4179708,
  0]

private def u130 : List Nat :=
[0, 194962922, 389206505, 582730757, 775535685, 967621294, 1158987592, 1349634582, 1539562270, 1728770660,
  1917259757, 2105029564, 2292080082, 2478411313, 2664023258, 2848915917, 3033089289, 3216543373, 3399278164, 3581293658,
  3762589850, 3943166733, 4123024297, 4302162534, 4480581430, 4658280971, 4835261143, 5011521930, 5187063314, 5361885277,
  5535987797, 5709370856, 5882034433, 6053978506, 6225203053, 6395708053, 6565493482, 6734559318, 6902905539, 7070532122,
  7237439045, 7403626288, 7569093827, 7733841641, 7897869710, 8061178014, 8223766534, 8385635252, 8546784148, 8707213207,
  8866922412, 9025911749, 9184181203, 9341730761, 9498560413, 9654670145, 9810059950, 9964729819, 10118679745, 10271909722,
  10424419746, 10576209814, 10727279923, 10877630074, 11027260268, 11176170507, 11324360796, 11471831140, 11618581547, 11764612024,
  11909922582, 12054513233, 12198383990, 12341534867, 12483965881, 12625677050, 12766668392, 12906939928, 13046491679, 13185323669,
  13323435923, 13460828466, 13597501326, 13733454532, 13868688111, 14003202095, 14136996515, 14270071404, 14402426796, 14534062725,
  14664979226, 14795176336, 14924654091, 15053412528, 15181451686, 15308771604, 15435372320, 15561253874, 15686416305, 15810859654,
  15934583961, 16057589264, 16179875604, 16301443021, 16422291553, 16542421240, 16661832121, 16780524233, 16898497613, 17015752298,
  17132288322, 17248105719, 17363204523, 17477584765, 17591246475, 17704189682, 17816414412, 17927920689, 18038708536, 18148777974,
  18258129019, 18366761687, 18474675990, 18581871937, 18688349534, 18794108784, 18899149686, 19003472235, 19107076421, 19209962232,
  19312129651, 19413578653, 19514309211, 19614321293, 19713614859, 19812189865, 19910046259, 20007183984, 20103602975, 20199303160,
  20294284459, 20388546783, 20482090036, 20574914112, 20667018894, 20758404256, 20849070060, 20939016158, 21028242389, 21116748578,
  21204534536, 21291600059, 21377944927, 21463568902, 21548471763, 21632653308, 21716113353, 21798851729, 21880868285, 21962162882,
  22042735406, 22122585751, 22201713826, 22280119555, 22357802875, 22434763739, 22511002111, 22586517968, 22661311301, 22735382112,
  22808730415, 22881356234, 22953259606, 23024440577, 23094899204, 23164635553, 23233649701, 23301941732, 23369511741, 23436359828,
  23502486104, 23567890687, 23632573701, 23696535278, 23759775556, 23822294680, 23884092800, 23945170073, 24005526659, 24065162724,
  24124078438, 24182273975, 24239749513, 24296505234, 24352541328, 24407857996, 24462455442, 24516333870, 24569493487, 24621934497,
  24673657108, 24724661525, 24774947953, 24824516602, 24873367680, 24921501393, 24968917945, 25015617536, 25061600364, 25106866623,
  25151416505, 25195250197, 25238367883, 25280769740, 25322455942, 25363426656, 25403682045, 25443222266, 25482047468, 25520157797,
  25557553392, 25594234384, 25630200896, 25665453041, 25699990924, 25733814639, 25766924272, 25799319897, 25831001576, 25861969362,
  25892223294, 25921763400, 25950589694, 25978702177, 26006100837, 26032785648, 26058756568, 26084013538, 26108556485, 26132385317,
  26155499925, 26177900182, 26199585942, 26220557039, 26240813288, 26260354481, 26279180389, 26297290760, 26314685319, 26331363766,
  26347325775, 26362570994, 26377099044, 26390909516, 26404001973, 26416375946, 26428030936, 26438966408, 26449181793, 26458676485,
  26467449839, 26475501171, 26482829753, 26489434815, 26495315539, 26500471060, 26504900462, 26508602773, 26511576964, 26513821947,
  26515336568, 26516119604, 26516169759, 26515485659, 26514065845, 26511908765, 26509012769, 26505376095, 26500996862, 26495873052,
  26490002496, 26483382851, 26476011561, 26467890749, 26459022583, 26449409112, 26439052221, 26427953843, 26416115874, 26403540893,
  26390230119, 26376185377, 26361408458, 26345901113, 26329665057, 26312701967, 26295013483, 26276601208, 26257466662, 26237611373,
  26217036831, 26195744488, 26173735758, 26151012020, 26127574564, 26103424690, 26078563661, 26052992702, 26026712998, 25999725646,
  25972031754, 25943632391, 25914528587, 25884721332, 25854211577, 25823000233, 25791088169, 25758476163, 25725165004, 25691155440,
  25656448179, 25621043887, 25584943188, 25548147339, 25510658113, 25472475874, 25433601059, 25394033943, 25353774759, 25312823812,
  25271181243, 25228847147, 25185822304, 25142106710, 25097700313, 25052603013, 25006814661, 24960335061, 24913163965, 24865301205,
  24816746431, 24767499240, 24717559175, 24666925864, 24615598741, 24563577185, 24510860660, 24457448429, 24403340138, 24348535075,
  24293032316, 24236830878, 24179929710, 24122327698, 24064023821, 24005016830, 23945305404, 23884888153, 23823763614, 23761930421,
  23699386958, 23636131529, 23572162358, 23507477850, 23442076199, 23375955109, 23309112612, 23241546554, 23173254511, 23104234277,
  23034483199, 22963998918, 22892778521, 22820819280, 22748118266, 22674672413, 22600478556, 22525533369, 22449833354, 22373374895,
  22296154222, 22218167405, 22139410362, 22059878795, 21979568406, 21898474507, 21816592199, 21733916362, 21650441644, 21566162437,
  21481072872, 21395166789, 21308437726, 21220878892, 21132483229, 21043243181, 20953150773, 20862197578, 20770374667, 20677672558,
  20584081165, 20489589719, 20394186722, 20297859756, 20200595414, 20102379147, 20003195057, 19903025658, 19801851509, 19699650766,
  19596398517, 19492065068, 19387255970, 19281979146, 19176221217, 19069963199, 18963213033, 18855967838, 18748318310, 18640090148,
  18531363639, 18422135769, 18312403488, 18202163700, 18091413266, 17980149004, 17868367689, 17756060145, 17643228960, 17529870766,
  17415982145, 17301559630, 17186599701, 17071092597, 16955040890, 16838440899, 16721288898, 16603581079, 16485307119, 16366469579,
  16247064493, 16127087807, 16006535412, 15885403132, 15763686725, 15641381875, 15518477267, 15394975374, 15270871658, 15146161500,
  15020840200, 14894902977, 14768432737, 14641497857, 14513917001, 14385699780, 14256825915, 14127289906, 13997101539, 13866239727,
  13734698677, 13602567505, 13469745019, 13336225038, 13202001285, 13067067324, 12931416599, 12795042433, 12657955123, 12520130506,
  12381561461, 12242240672, 12102178694, 11961349846, 11819746339, 11677378880, 11534220533, 11390320490, 11245631892, 11100126483,
  10953795258, 10806628939, 10658618030, 10509773641, 10360064861, 10209481408, 10058012741, 9905647981, 9752398439, 9598230101,
  9443131110, 9287089278, 9130126347, 8972213167, 8813284355, 8653380459, 8492475007, 8330530883, 8167573948, 8003544041,
  7838476586, 7672297188, 7505027048, 7336637374, 7167107343, 6996421045, 6824554207, 6651481352, 6477183582, 6301637264,
  6124817897, 5946701757, 5767256533, 5586478189, 5404311394, 5220724319, 5035683406, 4849152921, 4661094669, 4471468869,
  4280231969, 4087338541, 3892739247, 3696392641, 3498226859, 3298180103, 3096185344, 2892169061, 2686050563, 2477741426,
  2267143087, 2054149988, 1838631033, 1620445257, 1399430558, 1175397350, 948123112, 717336184, 482704788, 243808457,
  0]

private def c170_out : List Nat :=
[0, 166291837, 331972284, 497041247, 661498631, 825344338, 988578269, 1151200323, 1313210397, 1474608386,
  1635394182, 1795567676, 1955128755, 2114077303, 2272413203, 2430136333, 2587246569, 2743743783, 2899627844, 3054898617,
  3209555962, 3363599737, 3517029794, 3669845980, 3822048138, 3973636106, 4124609716, 4274968793, 4424713158, 4573842624,
  4722356996, 4870256074, 5017539647, 5164207497, 5310259416, 5455695205, 5600514679, 5744717665, 5888304000, 6031273531,
  6173626113, 6315361611, 6456479898, 6596980856, 6736864377, 6876130360, 7014778713, 7152809351, 7290222198, 7427017186,
  7563194253, 7698753346, 7833694419, 7968017432, 8101722354, 8234809158, 8367277826, 8499128345, 8630360709, 8760974920,
  8890970986, 9020348919, 9149108738, 9277250468, 9404774138, 9531679783, 9657967444, 9783637165, 9908688996, 10033122992,
  10156939212, 10280137719, 10402718581, 10524681869, 10646027660, 10766756033, 10886867073, 11006360866, 11125237503, 11243497077,
  11361139688, 11478165435, 11594574421, 11710366752, 11825542536, 11940101884, 12054044908, 12167371724, 12280082449, 12392177202,
  12503656103, 12614519276, 12724766844, 12834398932, 12943415667, 13051817176, 13159603587, 13266775030, 13373331634, 13479273529,
  13584600846, 13689313715, 13793412267, 13896896633, 13999766943, 14102023327, 14203665915, 14304694835, 14405110215, 14504912182,
  14604100862, 14702676379, 14800638857, 14897988417, 14994725182, 15090849278, 15186360829, 15281259957, 15375546780, 15469221414,
  15562283972, 15654734562, 15746573291, 15837800263, 15928415580, 16018419339, 16107811632, 16196592547, 16284762167, 16372320571,
  16459267833, 16545604022, 16631329201, 16716443428, 16800946755, 16884839229, 16968120890, 17050791772, 17132851903, 17214301306,
  17295139998, 17375367987, 17454985275, 17533991856, 17612387715, 17690172831, 17767347173, 17843910702, 17919863369, 17995205117,
  18069935879, 18144055579, 18217564131, 18290461437, 18362747391, 18434421875, 18505484760, 18575935904, 18645775155, 18715002348,
  18783617304, 18851619832, 18919009728, 18985786772, 19051950732, 19117501360, 19182438392, 19246761550, 19310470538, 19373565043,
  19436044736, 19497909269, 19559158275, 19619791368, 19679808142, 19739208170, 19797991004, 19856156173, 19913703184, 19970631517,
  20026940629, 20082629949, 20137698879, 20192146791, 20245973029, 20299176903, 20351757692, 20403714638, 20455046947, 20505753785,
  20555834278, 20605287507, 20654112506, 20702308259, 20749873697, 20796807692, 20843109053, 20888776521, 20933808761, 20978204353,
  21021961783, 21065079428, 21107555533, 21149391591, 21190589075, 21231149803, 21271075741, 21310368288, 21349028825, 21387058688,
  21424459221, 21461231748, 21497377575, 21532897988, 21567794229, 21602067547, 21635719172, 21668750315, 21701162169, 21732955880,
  21764132550, 21794693314, 21824639344, 21853971683, 21882691328, 21910799367, 21938296841, 21965184800, 21991464415, 22017136641,
  22042202383, 22066662558, 22090518120, 22113769945, 22136418891, 22158465795, 22179911475, 22200756730, 22221002369, 22240649181,
  22259697904, 22278149258, 22296003972, 22313262757, 22329926364, 22345995462, 22361470605, 22376352389, 22390641391, 22404338718,
  22417444444, 22429959115, 22441883257, 22453217375, 22463961952, 22474117449, 22483684307, 22492662946, 22501053727, 22508857026,
  22516073196, 22522702569, 22528745454, 22534202137, 22539072845, 22543357819, 22547057277, 22550171414, 22552700401, 22554644347,
  22556003376, 22556777588, 22556967058, 22556571836, 22555591948, 22554027395, 22551878152, 22549144128, 22545825246, 22541921404,
  22537432473, 22532358296, 22526698691, 22520453963, 22513624817, 22506210889, 22498211873, 22489627344, 22480456849, 22470699994,
  22460356264, 22449425112, 22437906519, 22425799871, 22413104521, 22399819789, 22385944961, 22371479289, 22356421989, 22340772342,
  22324529493, 22307692548, 22290260577, 22272232715, 22253607954, 22234385244, 22214563605, 22194141903, 22173119302, 22151494694,
  22129266811, 22106434340, 22082995921, 22058950145, 22034295678, 22009031012, 21983154587, 21956664789, 21929559950, 21901838479,
  21873498594, 21844538453, 21814956154, 21784749932, 21753917863, 21722457649, 21690367244, 21657644457, 21624286893, 21590292322,
  21555658173, 21520382100, 21484461331, 21447893236, 21410675030, 21372803823, 21334276648, 21295090411, 21255241888, 21214727762,
  21173544595, 21131688827, 21089156777, 21045944597, 21002048436, 20957464142, 20912187397, 20866213713, 20819538417, 20772156638,
  20724063300, 20675253099, 20625720495, 20575459689, 20524464673, 20472729050, 20420246096, 20367008731, 20313009484, 20258240450,
  20202693251, 20146358976, 20089228142, 20031290549, 19972535223, 19912950298, 19852522856, 19791238737, 19729082255, 19666035842,
  19602079519, 19537189238, 19471911156, 19406243533, 19340246208, 19273946427, 19207249769, 19140154431, 19072654324, 19004751873,
  18936445219, 18867732482, 18798611761, 18729076749, 18659129897, 18588769244, 18517992809, 18446798590, 18375180041, 18303130533,
  18230657109, 18157766894, 18084439278, 18010667402, 17936467814, 17861833621, 17786767363, 17711290730, 17635367946, 17558991866,
  17482164983, 17404894724, 17327168885, 17248985035, 17170340705, 17091233418, 17011660654, 16931624968, 16851123811, 16770149429,
  16688699166, 16606775610, 16524376072, 16441508472, 16358159429, 16274309955, 16189967990, 16105130650, 16019888627, 15934067618,
  15847747906, 15760926477, 15673600274, 15585766200, 15497421113, 15408561828, 15319185115, 15229281797, 15138854457, 15047899724,
  14956414177, 14864394346, 14771836707, 14678731495, 14585081278, 14490882371, 14396131045, 14300823488, 14204949373, 14108511256,
  14011505168, 13913927050, 13815772789, 13717038205, 13617719050, 13517811004, 13417302748, 13316196750, 13214488467, 13112173275,
  13009246469, 12905703263, 12801626557, 12697084723, 12591896418, 12486071248, 12379588929, 12272443954, 12164646104, 12056174285,
  11947022697, 11837280450, 11726846344, 11615714193, 11503877712, 11391330457, 11278065865, 11164077251, 11049374904, 10933934654,
  10817749371, 10700811730, 10583132277, 10464685322, 10345463066, 10225476208, 10104697800, 9983177024, 9860867011, 9737739494,
  9613785457, 9488995610, 9363360444, 9236891057, 9109556525, 8981346553, 8852250586, 8722257730, 8591379281, 8459581209,
  8326851642, 8193178375, 8058583132, 7923036744, 7786473810, 7648934858, 7510393394, 7370812283, 7230217360, 7088548442,
  6945840928, 6802020396, 6657108020, 6511074979, 6363900420, 6215568401, 6066054614, 5915333545, 5763386260, 5610189083,
  5455717471, 5299947653, 5142847270, 4984412232, 4824587151, 4663340137, 4500637566, 4336443632, 4170720063, 4003426994,
  3834520777, 3663955884, 3491682863, 3317660142, 3141815718, 2964087633, 2784408680, 2602705133, 2418896066, 2232892778,
  2044596383, 1853900929, 1660674844, 1464776567, 1266043227, 1064284216, 859275580, 650743510, 438352647, 221675362,
  0]

private def c171_out : List Nat :=
[0, 163458622, 326317368, 488576187, 650235024, 811293824, 971752527, 1131611071, 1290869393, 1449527425,
  1607585097, 1765042336, 1921899065, 2078155204, 2233810669, 2388865372, 2543319222, 2697172123, 2850423975, 3003074673,
  3155124108, 3306572165, 3457418724, 3607663659, 3757306839, 3906348126, 4054787376, 4202624437, 4349859150, 4496491348,
  4642520856, 4787947489, 4932771072, 5076991439, 5220608435, 5363621918, 5506031754, 5647837818, 5789039992, 5929638168,
  6069632246, 6209022133, 6347807744, 6485989001, 6623565835, 6760538183, 6896905990, 7032669208, 7167827795, 7302381715,
  7436330940, 7569675449, 7702415225, 7834550258, 7966080544, 8097006085, 8227326889, 8357042970, 8486154348, 8614661047,
  8742563097, 8869860532, 8996553391, 9122641719, 9248125564, 9373004978, 9497280018, 9620950745, 9744017224, 9866479524,
  9988337717, 10109591878, 10230242087, 10350288428, 10469730986, 10588569850, 10706805112, 10824436867, 10941465214, 11057890252,
  11173712084, 11288930814, 11403546549, 11517559397, 11630969468, 11743776875, 11855981731, 11967584151, 12078584251, 12188982149,
  12298777964, 12407971815, 12516563822, 12624554106, 12731942788, 12838729991, 12944915836, 13050500445, 13155483940, 13259866442,
  13363648073, 13466828954, 13569409206, 13671388948, 13772768299, 13873547377, 13973726298, 14073305177, 14172284129, 14270663265,
  14368442696, 14465622531, 14562202879, 14658183853, 14753565563, 14848348117, 14942531619, 15036116170, 15129101867, 15221488805,
  15313277074, 15404466763, 15495057957, 15585050738, 15674445181, 15763241359, 15851439337, 15939039178, 16026040938, 16112444668,
  16198250415, 16283458218, 16368068112, 16452080125, 16535494279, 16618310591, 16700529069, 16782149718, 16863172535, 16943597511,
  17023424627, 17102653859, 17181285172, 17259318525, 17336753868, 17413591143, 17489830281, 17565471204, 17640513826, 17714958051,
  17788803771, 17862050870, 17934699221, 18006748686, 18078199115, 18149050346, 18219302206, 18288954509, 18358007057, 18426459638,
  18494312026, 18561563982, 18628215253, 18694265570, 18759714649, 18824562191, 18888807879, 18952451381, 19015492347, 19077930408,
  19139765176, 19200996246, 19261623191, 19321645565, 19381062899, 19439874703, 19498080463, 19555679641, 19612671673, 19669055969,
  19724831912, 19779998856, 19834556124, 19888503010, 19941838773, 19994562638, 20046673792, 20098171385, 20149054525, 20199322276,
  20248973656, 20298007633, 20346423123, 20394218983, 20441394008, 20487946925, 20533876385, 20579180957, 20623859116, 20667909228,
  20711329530, 20754121448, 20796286388, 20837825739, 20878741231, 20919034744, 20958707595, 20997761081, 21036196457, 21074014985,
  21111217909, 21147806454, 21183781827, 21219145191, 21253897716, 21288040555, 21321574842, 21354501692, 21386822176, 21418537320,
  21449648185, 21480155867, 21510061336, 21539365516, 21568069421, 21596174021, 21623680293, 21650589336, 21676902034, 21702619224,
  21727741752, 21752270502, 21776206283, 21799549884, 21822302075, 21844463607, 21866035213, 21887017635, 21907411596, 21927217771,
  21946436813, 21965069389, 21983116145, 22000577769, 22017454868, 22033747933, 22049457500, 22064584084, 22079128728, 22093091449,
  22106472734, 22119273049, 22131492839, 22143132530, 22154192525, 22164673208, 22174574940, 22183898027, 22192642789, 22200809524,
  22208398508, 22215409995, 22221844217, 22227701348, 22232981575, 22237685064, 22241811956, 22245362371, 22248336367, 22250734016,
  22252555368, 22253800447, 22254469254, 22254561765, 22254077932, 22253017682, 22251380875, 22249167388, 22246377071, 22243009748,
  22239065216, 22234543247, 22229444097, 22223768421, 22217515811, 22210685916, 22203278269, 22195292374, 22186727794, 22177583972,
  22167860320, 22157556774, 22146672680, 22135207351, 22123160067, 22110530074, 22097316586, 22083518780, 22069135900, 22054167052,
  22038611306, 22022467694, 22005735316, 21988413126, 21970500040, 21951995042, 21932896965, 21913204936, 21892917812, 21872034293,
  21850553033, 21828472640, 21805791675, 21782508770, 21758622387, 21734130935, 21709032772, 21683326200, 21657009599, 21630081158,
  21602539008, 21574381219, 21545605999, 21516211397, 21486195090, 21455555007, 21424288932, 21392394447, 21359869297, 21326710890,
  21292916856, 21258484403, 21223410879, 21187693480, 21151329296, 21114315340, 21076648501, 21038325537, 20999343114, 20959697779,
  20919385956, 20878403951, 20836747901, 20794413944, 20751397915, 20707695488, 20663302164, 20618213263, 20572423906, 20525929012,
  20478723273, 20430801146, 20382156832, 20332784322, 20282677221, 20231828809, 20180232012, 20127879368, 20074762984, 20020874494,
  19966205004, 19910745051, 19854484459, 19797412283, 19739516690, 19680784801, 19621202503, 19560754165, 19499422285, 19437186963,
  19374024253, 19310475474, 19246538894, 19182212773, 19117556950, 19052598671, 18987243515, 18921489678, 18855331073, 18788770124,
  18721804972, 18654433736, 18586654517, 18518461007, 18449855657, 18380836506, 18311401573, 18241548855, 18171271808, 18100563802,
  18029431879, 17957883166, 17885897052, 17813466678, 17740608591, 17667315900, 17593591144, 17519456012, 17444874729, 17369840151,
  17294354770, 17218426013, 17142041675, 17065199326, 16987896498, 16910130713, 16831899451, 16753205267, 16674045611, 16594412730,
  16514303968, 16433721913, 16352663876, 16271137778, 16189130236, 16106622264, 16023621800, 15940125961, 15856225439, 15771745932,
  15686767722, 15601287794, 15515303093, 15428810520, 15341806934, 15254289150, 15166253939, 15077692122, 14988606284, 14898993053,
  14808849008, 14718170678, 14626954541, 14535190830, 14442882115, 14350024710, 14256614885, 14162648829, 14068116216, 13973019600,
  13877355014, 13781118397, 13684305637, 13586912555, 13488934902, 13390368358, 13291201604, 13191437108, 13091070327, 12990096637,
  12888511333, 12786309628, 12683574423, 12580374091, 12476527287, 12372043619, 12266902801, 12161099327, 12054642978, 11947512660,
  11839702573, 11731301827, 11622209223, 11512418573, 11401923594, 11290717841, 11178794751, 11066147639, 10952786794, 10838688046,
  10723844264, 10608248124, 10491910172, 10374804719, 10256923965, 10138278609, 10018841702, 9898662428, 9777693917, 9655907902,
  9533295366, 9409847020, 9285553356, 9160425471, 9034432441, 8907563971, 8779809506, 8651158152, 8521621204, 8391164634,
  8259776569, 8127444803, 7994191061, 7859986174, 7724764741, 7588567290, 7451367328, 7313127718, 7173874297, 7033546881,
  6892180869, 6749701839, 6606130965, 6461439426, 6315606368, 6168615850, 6020443564, 5871063997, 5720458213, 5568602537,
  5415472427, 5261044111, 5105285229, 4948191692, 4789708113, 4629802601, 4468441531, 4305589099, 4141207031, 3975255463,
  3807690747, 3638467355, 3467535836, 3294854617, 3120351694, 2943965111, 2765627660, 2585265615, 2402798050, 2218136264,
  2031181370, 1841827417, 1649942834, 1455386058, 1257994219, 1057576709, 853909575, 646719007, 435669645, 220333861,
  0]

private def c172_m0 : List Nat :=
[0, 161102147, 321613401, 481533735, 640863118, 799601517, 957748895, 1115305212, 1272270423, 1428644482,
  1584427336, 1739618930, 1894219205, 2048228096, 2201645534, 2354471445, 2506705751, 2658348368, 2809399206, 2959858169,
  3109725156, 3259000059, 3407682763, 3555773146, 3703271078, 3850176421, 3996489029, 4142208745, 4287335423, 4431868924,
  4575809118, 4719155884, 4861909111, 5004068698, 5145634554, 5286606593, 5426984739, 5566768922, 5705959079, 5844555155,
  5982557101, 6119964875, 6256778442, 6392997773, 6528622846, 6663653644, 6798090157, 6931932381, 7065180317, 7197833972,
  7329893358, 7461358493, 7592229399, 7722506104, 7852188642, 7981277051, 8109771375, 8237671661, 8364977961, 8491690332,
  8617808834, 8743333532, 8868264494, 8992601791, 9116345499, 9239495696, 9362052465, 9484015891, 9605386063, 9726163071,
  9846347010, 9965937978, 10084936074, 10203341401, 10321154062, 10438374164, 10555001818, 10671037135, 10786480227, 10901331208,
  11015590195, 11129257304, 11242332654, 11354816366, 11466708560, 11578009358, 11688718883, 11798837258, 11908364607, 12017301055,
  12125646727, 12233401747, 12340566241, 12447140333, 12553124149, 12658517813, 12763321448, 12867535178, 12971159126, 13074193413,
  13176638160, 13278493487, 13379759513, 13480436355, 13580524128, 13680022945, 13778932919, 13877254160, 13974986776, 14072130873,
  14168686558, 14264653940, 14360033125, 14454824216, 14549027313, 14642642513, 14735669908, 14828109587, 14919961634, 15011226134,
  15101903165, 15191992802, 15281495114, 15370410166, 15458738017, 15546478722, 15633632330, 15720198885, 15806178424, 15891570979,
  15976376576, 16060595235, 16144226969, 16227271785, 16309729683, 16391600658, 16472884697, 16553581781, 16633691883, 16713214967,
  16792150988, 16870499895, 16948261627, 17025436115, 17102023280, 17178023033, 17253435276, 17328259902, 17402496793, 17476145820,
  17549206845, 17621679718, 17693564278, 17764860351, 17835567753, 17905686285, 17975215736, 18044155883, 18112506489, 18180267301,
  18247438055, 18314018469, 18380008247, 18445407078, 18510214633, 18574430567, 18638054518, 18701086105, 18763524928, 18825370569,
  18886622590, 18947280532, 19007343915, 19066812236, 19125684970, 19183961566, 19241641450, 19298724020, 19355208647, 19411094674,
  19466381414, 19521068148, 19575154126, 19628638562, 19681520634, 19733799480, 19785474200, 19836543848, 19887007434, 19936863917,
  19986112205, 20034751147, 20082779531, 20130196077, 20176999432, 20223188159, 20268760728, 20313715504, 20358050721, 20401767747,
  20444867931, 20487352605, 20529223083, 20570481018, 20611128214, 20651165914, 20690595344, 20729417686, 20767634131, 20805245852,
  20842254004, 20878659724, 20914464105, 20949668250, 20984273242, 21018280147, 21051690014, 21084503847, 21116722605, 21148347284,
  21179378914, 21209818401, 21239666604, 21268924474, 21297592916, 21325672846, 21353165299, 21380071097, 21406391015, 21432125838,
  21457276390, 21481843420, 21505827657, 21529229813, 21552050580, 21574290632, 21595950653, 21617031310, 21637533220, 21657456981,
  21676803202, 21695572474, 21713765430, 21731382622, 21748424488, 21764891509, 21780784147, 21796103389, 21810849202, 21825022021,
  21838622261, 21851650315, 21864106557, 21875991341, 21887305000, 21898047846, 21908220136, 21917822141, 21926854110, 21935316270,
  21943208829, 21950531971, 21957285824, 21963470528, 21969086203, 21974132945, 21978610828, 21982519865, 21985860084, 21988631491,
  21990834066, 21992467767, 21993532528, 21994028258, 21993954841, 21993312097, 21992099860, 21990317940, 21987966120, 21985044158,
  21981551785, 21977489215, 21972857060, 21967654872, 21961882263, 21955538728, 21948623734, 21941136808, 21933077357, 21924444757,
  21915238906, 21905459115, 21895104662, 21884174794, 21872668723, 21860585629, 21847924657, 21834685017, 21820865784, 21806465996,
  21791484653, 21775920824, 21759773434, 21743041367, 21725723578, 21707818870, 21689326339, 21670244814, 21650572967, 21630309424,
  21609452766, 21588001527, 21565954313, 21543309560, 21520065652, 21496220921, 21471773646, 21446722181, 21421064692, 21394799287,
  21367924014, 21340437058, 21312336446, 21283619835, 21254285132, 21224330102, 21193752307, 21162549474, 21130718992, 21098258473,
  21065165108, 21031436228, 20997069013, 20962060538, 20926407801, 20890107677, 20853156911, 20815552157, 20777289950, 20738366703,
  20698778712, 20658522105, 20617593011, 20575987257, 20533700510, 20490728268, 20447065844, 20402708359, 20357650728, 20311887643,
  20265413562, 20218222688, 20170309016, 20121666157, 20072287398, 20022165676, 19971293540, 19919663111, 19867266040, 19814093453,
  19760135911, 19705383264, 19649824599, 19593448119, 19536240988, 19478189142, 19419277007, 19359487150, 19298799753, 19237190975,
  19175197833, 19112818621, 19050051608, 18986895054, 18923408798, 18859620086, 18795434497, 18730850228, 18665861190, 18600469808,
  18534674223, 18468472555, 18401862903, 18334838960, 18267403177, 18199553593, 18131288227, 18062605077, 17993497597, 17923959158,
  17853996802, 17783617656, 17712801109, 17641540302, 17569851782, 17497728658, 17425173469, 17352207904, 17278796188, 17204931177,
  17130615363, 17055856173, 16980641402, 16904968620, 16828835359, 16752239141, 16675177446, 16597652829, 16519662740, 16441199426,
  16362260231, 16282847743, 16202959274, 16122602743, 16041764769, 15960426364, 15878595468, 15796269196, 15713538242, 15630228302,
  15546419659, 15462109298, 15377294164, 15291971158, 15206137139, 15119788922, 15032923278, 14945531028, 14857614757, 14769171093,
  14680196615, 14590687853, 14500641283, 14410047139, 14318907991, 14227220153, 14134979896, 14042183407, 13948820361, 13854893313,
  13760398294, 13665331245, 13569688053, 13473464538, 13376656452, 13279259475, 13181262288, 13082667359, 12983470145, 12883666022,
  12783250285, 12682218147, 12580652509, 12478621744, 12375944508, 12272630407, 12168659156, 12064025250, 11958738469, 11852777718,
  11746137198, 11638906020, 11530982983, 11422361900, 11313036488, 11203000302, 11092246779, 10980769234, 10868577956, 10755648775,
  10641974561, 10527547988, 10412379603, 10296443717, 10179732530, 10062256741, 9943989402, 9824979695, 9705180751, 9584564303,
  9463121335, 9340842557, 9217718460, 9093760142, 8968936679, 8843237776, 8716652878, 8589171091, 8460803711, 8331516708,
  8201298210, 8070136011, 7938051836, 7805016517, 7670964651, 7535936767, 7399906372, 7262836329, 7124752475, 6985594626,
  6845398181, 6704088718, 6561687411, 6418165439, 6273501949, 6127680998, 5980678280, 5832468280, 5683032063, 5532345955,
  5380385412, 5227126663, 5072537348, 4916613378, 4759299366, 4600563421, 4440371919, 4278689054, 4115476554, 3950694553,
  3784299404, 3616245579, 3446483627, 3274971975, 3101638619, 2926421603, 2749253719, 2570061241, 2388763243, 2205271024,
  2019485697, 1831301312, 1640586296, 1447199087, 1250976816, 1051728873, 849231306, 643210305, 433330510, 219164293,
  0]

private def c172_out : List Nat :=
[0, 161100209, 321609533, 481527945, 640855414, 799591907, 957737387, 1115291814, 1272255144, 1428627329,
  1584408318, 1739598056, 1894196482, 2048203533, 2201619139, 2354443227, 2506675718, 2658316528, 2809365568, 2959822742,
  3109687948, 3258961079, 3407642019, 3555730647, 3703226833, 3850130439, 3996441318, 4142159315, 4287284282, 4431816081,
  4575754582, 4719099664, 4861851216, 5004009137, 5145573336, 5286543727, 5426920234, 5566702787, 5705891323, 5844485787,
  5982486131, 6119892312, 6256704295, 6392922051, 6528545558, 6663574800, 6798009767, 6931850453, 7065096861, 7197748997,
  7329806874, 7461270509, 7592139925, 7722415149, 7852096215, 7981183162, 8109676033, 8237574876, 8364879743, 8491590690,
  8617707778, 8743231071, 8868160637, 8992496548, 9116238879, 9239387710, 9361943122, 9483905201, 9605274035, 9726049715,
  9846232336, 9965821995, 10084818792, 10203222829, 10321034210, 10438253041, 10554879434, 10670913500, 10786355351, 10901205101,
  11015462866, 11129128763, 11242202911, 11354685430, 11466576440, 11577876064, 11688584425, 11798701646, 11908227851, 12017163164,
  12125507711, 12233261616, 12340425004, 12446998001, 12552980731, 12658373318, 12763175887, 12867388560, 12971011461, 13074044711,
  13176488431, 13278342740, 13379607757, 13480283600, 13580370383, 13679868221, 13778777226, 13877097507, 13974829173, 14071972330,
  14168527084, 14264493544, 14359871817, 14454662006, 14548864211, 14642478528, 14735505050, 14827943865, 14919795058, 15011058713,
  15101734909, 15191823720, 15281325216, 15370239462, 15458566517, 15546306435, 15633459266, 15720025053, 15806003834, 15891395640,
  15976200498, 16060418427, 16144049441, 16227093546, 16309550743, 16391421026, 16472704383, 16553400794, 16633510232, 16713032661,
  16791968037, 16870316309, 16948077415, 17025251286, 17101837843, 17177836998, 17253248653, 17328072700, 17402309021, 17475957487,
  17549017960, 17621490291, 17693374318, 17764669868, 17835376755, 17905494781, 17975023736, 18043963396, 18112313524, 18180073868,
  18247244162, 18313824125, 18379813462, 18445211860, 18510018992, 18574234512, 18637858058, 18700889249, 18763327685, 18825172948,
  18886424600, 18947082182, 19007145213, 19066613192, 19125485592, 19183761863, 19241441431, 19298523694, 19355008023, 19410893761,
  19466180220, 19520866683, 19574952398, 19628436580, 19681318406, 19733597016, 19785271508, 19836340937, 19886804312, 19936660593,
  19985908687, 20034547444, 20082575652, 20129992031, 20176795227, 20222983803, 20268556230, 20313510872, 20357845964, 20401562873,
  20444662949, 20487147523, 20529017909, 20570275761, 20610922882, 20650960515, 20690389885, 20729212176, 20767428578, 20805040264,
  20842048388, 20878454088, 20914258458, 20949462599, 20984067595, 21018074512, 21051484398, 21084298257, 21116517049, 21148141770,
  21179173449, 21209612992, 21239461259, 21268719200, 21297387721, 21325467736, 21352960282, 21379866180, 21406186205, 21431921142,
  21457071816, 21481638974, 21505623346, 21529025644, 21551846559, 21574086766, 21595746950, 21616827776, 21637329862, 21657253805,
  21676600216, 21695369684, 21713562843, 21731180244, 21748222325, 21764689568, 21780582434, 21795901911, 21810647965, 21824821032,
  21838421525, 21851449839, 21863906347, 21875791403, 21887105340, 21897848470, 21908021050, 21917623351, 21926655622, 21935118091,
  21943010964, 21950334426, 21957088604, 21963273640, 21968889652, 21973936737, 21978414968, 21982324359, 21985664938, 21988436710,
  21990639656, 21992273734, 21993338877, 21993834994, 21993761970, 21993119624, 21991907791, 21990126280, 21987774875, 21984853333,
  21981361385, 21977299245, 21972667525, 21967465778, 21961693614, 21955350530, 21948435992, 21940949527, 21932890542, 21924258413,
  21915053038, 21905273728, 21894919761, 21883990383, 21872484807, 21860402213, 21847741746, 21834502616, 21820683897, 21806284628,
  21791303809, 21775740509, 21759593652, 21742862123, 21725544876, 21707640715, 21689148735, 21670067766, 21650396479, 21630133501,
  21609277412, 21587826746, 21565780110, 21543135939, 21519892617, 21496048477, 21471601797, 21446550931, 21420894046, 21394629249,
  21367754588, 21340268248, 21312168256, 21283452269, 21254118194, 21224163796, 21193586638, 21162384445, 21130554608, 21098094737,
  21065002024, 21031273800, 20996907245, 20961899434, 20926247365, 20889947913, 20852997823, 20815393748, 20777132224, 20738209664,
  20698622363, 20658366450, 20617438053, 20575833000, 20533546958, 20490575424, 20446913712, 20402556942, 20357500030, 20311737668,
  20265264313, 20218074169, 20170161230, 20121519107, 20072141088, 20022020109, 19971148719, 19919519039, 19867122721, 19813950890,
  19759994107, 19705242223, 19649684324, 19593308613, 19536102254, 19478051184, 19419139828, 19359350753, 19298664141, 19237056152,
  19175063798, 19112685375, 19049919151, 18986763386, 18923277919, 18859489995, 18795305194, 18730721713, 18665733463, 18600342870,
  18534548074, 18468347194, 18401738330, 18334715175, 18267280180, 18199431385, 18131166807, 18062484445, 17993377754, 17923840103,
  17853878536, 17783500179, 17712684420, 17641424401, 17569736670, 17497614334, 17425059933, 17352095157, 17278684230, 17204820008,
  17130504982, 17055746581, 16980532599, 16904860606, 16828728133, 16752132703, 16675071797, 16597547968, 16519558668, 16441096143,
  16362157737, 16282746038, 16202858357, 16122502615, 16041665429, 15960327813, 15878497705, 15796172222, 15713442056, 15630132904,
  15546325049, 15462015477, 15377201131, 15291878914, 15206045684, 15119698256, 15032833400, 14945441939, 14857526456, 14769083580,
  14680109890, 14590601916, 14500556134, 14409962779, 14318824419, 14227137369, 14134897900, 14042102200, 13948739942, 13854813682,
  13760319451, 13665253190, 13569610786, 13473388059, 13376580762, 13279184574, 13181188175, 13082594034, 12983397608, 12883594273,
  12783179324, 12682147975, 12580583126, 12478553150, 12375876702, 12272563389, 12168592927, 12063959809, 11958673816, 11852713854,
  11746074123, 11638843733, 11530921485, 11422301191, 11312976568, 11202941171, 11092188437, 10980711680, 10868521191, 10755592798,
  10641919372, 10527493588, 10412325992, 10296390894, 10179680495, 10062205494, 9943938943, 9824930025, 9705131869, 9584516210,
  9463074030, 9340796040, 9217672732, 9093715203, 8968892528, 8843194413, 8716610304, 8589129305, 8460762713, 8331476498,
  8201258788, 8070097378, 7938013992, 7804979461, 7670928384, 7535901289, 7399871682, 7262802428, 7124719362, 6985562301,
  6845366644, 6704057969, 6561657450, 6418136266, 6273473564, 6127653402, 5980651472, 5832442261, 5683006833, 5532321513,
  5380361758, 5227103798, 5072515272, 4916592091, 4759278867, 4600543710, 4440352996, 4278670919, 4115459207, 3950677995,
  3784283635, 3616230599, 3446469435, 3274958571, 3101626004, 2926409776, 2749242680, 2570050990, 2388753780, 2205262349,
  2019477811, 1831294214, 1640579987, 1447193567, 1250972084, 1051724930, 849228151, 643207939, 433328933, 219163505,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 540 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 410 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 96456654 97204380 1000000 tailC_130_1024 410 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 267397908180 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    267397908180 * 747726 ^ 80 ≤ 22 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 22 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 540, (runPrimalTours 540 130 1024 80 (gsInitList180 540)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 540) (b := 130) (epsP := 1024) (s_sub_b := 410) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 96456654) (bp := 97204380) (p := 747726) (q := 1000000)
    (D := 1000000000) (A := 267397908180) (B := 22) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 540 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 370) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 540 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 369) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 540 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 368) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 540 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 368) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 540 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 540 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 540 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 540 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 540 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 540 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 540 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 540 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 161100200 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 540 W14_D_FIN W14_EPS_172 (runCone 540 w14OuterCone c172_out) = 161100200 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 161100200 D24 (1216517 * 1216517) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 540 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 540 540 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 540 540 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 540, (gsSchedUQ24_180 540 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 540 w14OuterStages = (runPrimalTours 540 172 W14_EPS_172 24 (runPrimalTours 540 171 W14_EPS_172 2 (runPrimalTours 540 170 W14_EPS_172 5 (runPrimalTours 540 130 W14_EPS_PRE 80 (gsInitList180 540))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 540 w14OuterStages = (runPrimalTours 540 172 44000 24 (runPrimalTours 540 171 44000 2 (runPrimalTours 540 170 44000 5 (runPrimalTours 540 130 1024 80 (gsInitList180 540))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 540, (runPrimalTours 540 170 44000 5 (runPrimalTours 540 130 1024 80 (gsInitList180 540))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 540, (runPrimalTours 540 171 44000 2 (runPrimalTours 540 170 44000 5 (runPrimalTours 540 130 1024 80 (gsInitList180 540)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 540 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 540) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 540) (le_refl 540)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 540) (le_refl 540)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 161100200 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 540 W14_D_FIN W14_EPS_172
            (runCone 540 w14OuterCone (gsSchedUQ24_180 540 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 540 W14_D_FIN W14_EPS_172 (runCone 540 w14OuterCone c172_out) := hmono_n
      _ = 161100200 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((161100200 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1216517 * 1216517 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
