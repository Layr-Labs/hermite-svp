import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 398` Hermite Multiplier (`gamma = 35482370 / 1000000 = 35.482370`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `119756974` (`gamma_exact = 35.482370 <= 35.482370`).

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
def W14_GAMMA_NUM : Nat := 35482370
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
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
[0, 1002777536, 2000503296, 2993177280, 3980799488, 4963369920, 5940888576, 6913355456, 7880770560, 8843133888,
  9800445440, 10752705216, 11699913216, 12642069440, 13579173888, 14511226560, 15438227456, 16360176576, 17277073920, 18188919488,
  19095713280, 19997455296, 20894145536, 21785784000, 22672370688, 23553905600, 24430388736, 25301820096, 26168199680, 27029527488,
  27885803520, 28737027776, 29583200256, 30424320960, 31260389888, 32091407040, 32917372416, 33738286016, 34554147840, 35364957888,
  36170716160, 36971422656, 37767077376, 38557680320, 39343231488, 40123730880, 40899178496, 41669574336, 42434918400, 43195210688,
  43950451200, 44700639936, 45445776896, 46185862080, 46920895488, 47650877120, 48375806976, 49095685056, 49810511360, 50520285888,
  51225008640, 51924679616, 52619298816, 53308866240, 53993381888, 54672845760, 55347257856, 56016618176, 56680926720, 57340183488,
  57994388480, 58643541696, 59287643136, 59926692800, 60560690688, 61189636800, 61813531136, 62432373696, 63046164480, 63654903488,
  64258590720, 64857226176, 65450809856, 66039341760, 66622821888, 67201250240, 67774626816, 68342951616, 68906224640, 69464445888,
  70017615360, 70565733056, 71108798976, 71646813120, 72179775488, 72707686080, 73230544896, 73748351936, 74261107200, 74768810688,
  75271462400, 75769062336, 76261610496, 76749106880, 77231551488, 77708944320, 78181285376, 78648574656, 79110812160, 79567997888,
  80020131840, 80467214016, 80909244416, 81346223040, 81778149888, 82205024960, 82626848256, 83043619776, 83455339520, 83862007488,
  84263623680, 84660188096, 85051700736, 85438161600, 85819570688, 86195928000, 86567233536, 86933487296, 87294689280, 87650839488,
  88001937920, 88347984576, 88688979456, 89024922560, 89355813888, 89681653440, 90002441216, 90318177216, 90628861440, 90934493888,
  91235074560, 91530603456, 91821080576, 92106505920, 92386879488, 92662201280, 92932471296, 93197689536, 93457856000, 93712970688,
  93963033600, 94208044736, 94448004096, 94682911680, 94912767488, 95137571520, 95357323776, 95572024256, 95781672960, 95986269888,
  96185815040, 96380308416, 96569750016, 96754139840, 96933477888, 97107764160, 97276998656, 97441181376, 97600312320, 97754391488,
  97903418880, 98047394496, 98186318336, 98320190400, 98449010688, 98572779200, 98691495936, 98805160896, 98913774080, 99017335488,
  99115845120, 99209302976, 99297709056, 99381063360, 99459365888, 99532616640, 99600815616, 99663962816, 99722058240, 99775101888,
  99823093760, 99866033856, 99903922176, 99936758720, 99964543488, 99987276480, 100004957696, 100017587136, 100025164800, 100027690688,
  100025164800, 100017587136, 100004957696, 99987276480, 99964543488, 99936758720, 99903922176, 99866033856, 99823093760, 99775101888,
  99722058240, 99663962816, 99600815616, 99532616640, 99459365888, 99381063360, 99297709056, 99209302976, 99115845120, 99017335488,
  98913774080, 98805160896, 98691495936, 98572779200, 98449010688, 98320190400, 98186318336, 98047394496, 97903418880, 97754391488,
  97600312320, 97441181376, 97276998656, 97107764160, 96933477888, 96754139840, 96569750016, 96380308416, 96185815040, 95986269888,
  95781672960, 95572024256, 95357323776, 95137571520, 94912767488, 94682911680, 94448004096, 94208044736, 93963033600, 93712970688,
  93457856000, 93197689536, 92932471296, 92662201280, 92386879488, 92106505920, 91821080576, 91530603456, 91235074560, 90934493888,
  90628861440, 90318177216, 90002441216, 89681653440, 89355813888, 89024922560, 88688979456, 88347984576, 88001937920, 87650839488,
  87294689280, 86933487296, 86567233536, 86195928000, 85819570688, 85438161600, 85051700736, 84660188096, 84263623680, 83862007488,
  83455339520, 83043619776, 82626848256, 82205024960, 81778149888, 81346223040, 80909244416, 80467214016, 80020131840, 79567997888,
  79110812160, 78648574656, 78181285376, 77708944320, 77231551488, 76749106880, 76261610496, 75769062336, 75271462400, 74768810688,
  74261107200, 73748351936, 73230544896, 72707686080, 72179775488, 71646813120, 71108798976, 70565733056, 70017615360, 69464445888,
  68906224640, 68342951616, 67774626816, 67201250240, 66622821888, 66039341760, 65450809856, 64857226176, 64258590720, 63654903488,
  63046164480, 62432373696, 61813531136, 61189636800, 60560690688, 59926692800, 59287643136, 58643541696, 57994388480, 57340183488,
  56680926720, 56016618176, 55347257856, 54672845760, 53993381888, 53308866240, 52619298816, 51924679616, 51225008640, 50520285888,
  49810511360, 49095685056, 48375806976, 47650877120, 46920895488, 46185862080, 45445776896, 44700639936, 43950451200, 43195210688,
  42434918400, 41669574336, 40899178496, 40123730880, 39343231488, 38557680320, 37767077376, 36971422656, 36170716160, 35364957888,
  34554147840, 33738286016, 32917372416, 32091407040, 31260389888, 30424320960, 29583200256, 28737027776, 27885803520, 27029527488,
  26168199680, 25301820096, 24430388736, 23553905600, 22672370688, 21785784000, 20894145536, 19997455296, 19095713280, 18188919488,
  17277073920, 16360176576, 15438227456, 14511226560, 13579173888, 12642069440, 11699913216, 10752705216, 9800445440, 8843133888,
  7880770560, 6913355456, 5940888576, 4963369920, 3980799488, 2993177280, 2000503296, 1002777536, 0]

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
[0, 144286613, 287853932, 430701831, 572830173, 714238809, 854927577, 994896303, 1134144799, 1272672860,
  1410480266, 1547566778, 1683932177, 1819576260, 1954498843, 2088699757, 2222178850, 2354935985, 2486971046, 2618283928,
  2748874540, 2878742806, 3007888664, 3136312065, 3264012974, 3390991369, 3517247240, 3642780589, 3767591429, 3891679786,
  4015045695, 4137689204, 4259610369, 4380809256, 4501285941, 4621040510, 4740073056, 4858383681, 4975972495, 5092839615,
  5208985166, 5324409280, 5439112096, 5553093758, 5666354416, 5778894226, 5890713350, 6001811952, 6112190203, 6221848278,
  6330786354, 6439004613, 6546503244, 6653282450, 6759342434, 6864683400, 6969305554, 7073209102, 7176394250, 7278861205,
  7380610171, 7481641358, 7581954974, 7681551225, 7780430314, 7878592442, 7976037807, 8072766604, 8168779024, 8264075254,
  8358655477, 8452519871, 8545668610, 8638101862, 8729819789, 8820822547, 8911110287, 9000683154, 9089541287, 9177684817,
  9265113867, 9351828550, 9437828970, 9523115223, 9607687394, 9691545556, 9774689773, 9857120096, 9938836566, 10019839209,
  10100128041, 10179703061, 10258564258, 10336711607, 10414145064, 10490864572, 10566870057, 10642161426, 10716738572, 10790601366,
  10863749664, 10936183299, 11007902085, 11078905816, 11149194262, 11218767171, 11287624268, 11355765253, 11423189800, 11489897557,
  11555888145, 11621161155, 11685716149, 11749552660, 11812670187, 11875068197, 11936746120, 11997703350, 12057939242, 12117453111,
  12176244231, 12234311831, 12291655093, 12348273152, 12404165091, 12459329939, 12513766668, 12567474189, 12620451348, 12672696922,
  12724209615, 12774988053, 12825030777, 12874336235, 12922902776, 12970728640, 13017811944, 13064150672, 13109742654, 13154585546,
  13198676794, 13242018520, 13284612892, 13326461958, 13367567605, 13407931765, 13447556334, 13486443891, 13524595654, 13562013450,
  13598699068, 13634654261, 13669880742, 13704380190, 13738154244, 13771204507, 13803532499, 13835139747, 13866027742, 13896197937,
  13925651746, 13954390546, 13982415627, 14009728291, 14036329800, 14062221379, 14087404213, 14111879399, 14135648045, 14158711220,
  14181069954, 14202725237, 14223678020, 14243929213, 14263479687, 14282330218, 14300481597, 14317934571, 14334689848, 14350748094,
  14366109933, 14380776622, 14394749934, 14408030233, 14420617955, 14432513377, 14443716731, 14454228322, 14464048291, 14473176733,
  14481614428, 14489361372, 14496417513, 14502782751, 14508456938, 14513439876, 14517731317, 14521331095, 14524238859, 14526454205,
  14527976678, 14528805905, 14528941320, 14528382301, 14527128314, 14525178621, 14522532868, 14519190343, 14515150123, 14510411223,
  14504972593, 14498833118, 14491991779, 14484447325, 14476198437, 14467243724, 14457581723, 14447211068, 14436130142, 14424337251,
  14411830618, 14398608649, 14384669536, 14370010983, 14354631024, 14338527504, 14321697999, 14304140302, 14285851762, 14266830019,
  14247072160, 14226575456, 14205336980, 14183353665, 14160622347, 14137139698, 14112902221, 14087906300, 14062148164, 14035623885,
  14008329380, 13980260351, 13951412500, 13921781138, 13891361367, 13860148069, 13828135889, 13795319220, 13761692193, 13727248648,
  13691982123, 13655885827, 13618952702, 13581175191, 13542545321, 13503054664, 13462694291, 13421454721, 13379325866, 13336296958,
  13292356498, 13247492070, 13201690266, 13154936536, 13107214984, 13058508123, 13008796512, 12958058306, 12906268596, 12853397684,
  12800051124, 12746236838, 12691941447, 12637145966, 12581858338, 12526075681, 12469888691, 12413123067, 12355859096, 12298093765,
  12239824022, 12181046771, 12121758875, 12061957151, 12001638374, 11940793368, 11879424721, 11817529064, 11755102981, 11692143004,
  11628645613, 11564601047, 11500011878, 11434874424, 11369184961, 11302939679, 11236128257, 11168753254, 11100810706, 11032296557,
  10963206700, 10893536958, 10823283089, 10752440776, 10680998705, 10608959350, 10536318172, 10463070552, 10389211790, 10314737105,
  10239729403, 10164257062, 10088138744, 10011384061, 9933972734, 9855899262, 9777173433, 9697774159, 9617695647, 9537027013,
  9455667065, 9373609622, 9290848408, 9207376985, 9123188798, 9038277169, 8952652396, 8866290317, 8779183810, 8691325559,
  8602726118, 8513359808, 8423218839, 8332313919, 8240618110, 8148180605, 8054954544, 7960911673, 7866042986, 7770339205,
  7673790834, 7576408983, 7478162741, 7379041826, 7279035698, 7178133476, 7076346472, 6973640671, 6870004218, 6765424924,
  6659924531, 6553473889, 6446007615, 6337566257, 6228123343, 6117641758, 6006147361, 5893579992, 5779975075, 5665258215,
  5549450612, 5432523475, 5314455982, 5195232222, 5074827922, 4953217605, 4830382373, 4706298592, 4580941763, 4454288161,
  4326305475, 4196989669, 4066285412, 3934160875, 3800582499, 3665514551, 3528918837, 3390755576, 3250981213, 3109550323,
  2966413567, 2821529499, 2674826255, 2526242036, 2375709815, 2223156069, 2068500109, 1911653509, 1752517709, 1590987147,
  1426930730, 1260207492, 1090655331, 918084661, 742272961, 562948571, 379779712, 192345919, 0]

private def eVec130 : List Nat :=
[0, 12922275, 25770589, 38544448, 51243370, 63866877, 76414496, 88885763, 101280220, 113597414,
  125836900, 137998239, 150081002, 162084772, 174009145, 185853725, 197618129, 209301982, 220904922, 232426597,
  243866664, 255224791, 266500655, 277693945, 288804357, 299831598, 310775383, 321635440, 332411502, 343103312,
  353710624, 364233198, 374670805, 385023223, 395290239, 405471648, 415567255, 425576870, 435500314, 445337412,
  455088002, 464751925, 474329033, 483819182, 493222237, 502538073, 511766566, 520907605, 529961083, 538926899,
  547804961, 556595183, 565297483, 573911790, 582438035, 590876158, 599226104, 607487824, 615661275, 623746421,
  631743231, 639651678, 647471744, 655203414, 662846679, 670401536, 677867987, 685246039, 692535703, 699736998,
  706849946, 713874572, 720810910, 727658996, 734418872, 741090582, 747674178, 754169715, 760577251, 766896850,
  773128580, 779272513, 785328724, 791297294, 797178307, 802971851, 808678016, 814296899, 819828600, 825273219,
  830630865, 835901647, 841085678, 846183076, 851193959, 856118452, 860956680, 865708775, 870374868, 874955096,
  879449598, 883858514, 888181991, 892420175, 896573218, 900641271, 904624492, 908523038, 912337070, 916066752,
  919712249, 923273731, 926751368, 930145334, 933455803, 936682954, 939826966, 942888021, 945866305, 948762002,
  951575302, 954306395, 956955473, 959522729, 962008361, 964412566, 966735544, 968977495, 971138624, 973219135,
  975219234, 977139129, 978979030, 980739148, 982419696, 984020887, 985542937, 986986063, 988350483, 989636416,
  990844083, 991974087, 993027024, 994003487, 994904065, 995729342, 996479896, 997156303, 997759132, 998288950,
  998746319, 999131795, 999445932, 999689279, 999862379, 999965774, 1000000000, 999965588, 999863067, 999692960,
  999455788, 999152066, 998782307, 998347018, 997846702, 997281862, 996652992, 995960586, 995205132, 994387115,
  993507016, 992565313, 991562480, 990498987, 989375301, 988191885, 986949197, 985647695, 984287830, 982870051,
  981394805, 979862532, 978273672, 976628660, 974927928, 973171904, 971361014, 969495680, 967576321, 965603352,
  963577185, 961498231, 959366894, 957183578, 954948683, 952662605, 950325738, 947938473, 945501198, 943014296,
  940478151, 937893141, 935259641, 932578024, 929848662, 927071920, 924248164, 921377756, 918461053, 915498412,
  912490187, 909436727, 906338382, 903195496, 900008413, 896777471, 893503008, 890185360, 886824858, 883421832,
  879976609, 876489513, 872960867, 869390991, 865780201, 862128813, 858437138, 854705486, 850934165, 847123481,
  843273735, 839385229, 835458260, 831493124, 827490116, 823449526, 819371643, 815256754, 811105145, 806917096,
  802692890, 798432803, 794137112, 789806091, 785440011, 781039143, 776603753, 772134108, 767630470, 763093102,
  758522262, 753918209, 749281197, 744611481, 739909311, 735174938, 730408609, 725610570, 720781065, 715920336,
  711028623, 706106165, 701153197, 696169956, 691156673, 686113579, 681040905, 675938876, 670807721, 665647662,
  660487603, 655327544, 650167485, 645007426, 639847367, 634687308, 629527249, 624367190, 619207131, 614047072,
  608887013, 603726954, 598566895, 593406836, 588246777, 583086718, 577926659, 572766600, 567606541, 562446482,
  557286423, 552126364, 546966305, 541806246, 536646187, 531486128, 526326069, 521166010, 516005951, 510845892,
  505685833, 500525774, 495365715, 490205656, 485045597, 479885538, 474725479, 469565420, 464405361, 459245302,
  454085243, 448925184, 443765125, 438605066, 433445007, 428284948, 423124889, 417964830, 412804771, 407644712,
  402484653, 397324594, 392164535, 387004476, 381844417, 376684358, 371524299, 366364240, 361204181, 356044122,
  350884063, 345724004, 340563945, 335403886, 330243827, 325083768, 319923709, 314763650, 309603591, 304443532,
  299283473, 294123414, 288963355, 283803296, 278643237, 273483178, 268323119, 263163060, 258003000, 252842940,
  247682880, 242522820, 237362760, 232202700, 227042640, 221882580, 216722520, 211562460, 206402400, 201242340,
  196082280, 190922220, 185762160, 180602100, 175442040, 170281980, 165121920, 159961860, 154801800, 149641740,
  144481680, 139321620, 134161560, 129001500, 123841440, 118681380, 113521320, 108361260, 103201200, 98041140,
  92881080, 87721020, 82560960, 77400900, 72240840, 67080780, 61920720, 56760660, 51600600, 46440540,
  41280480, 36120420, 30960360, 25800300, 20640240, 15480180, 10320120, 5160060, 0]

private def u130 : List Nat :=
[0, 144286614, 287853933, 430701832, 572830174, 714238810, 854927578, 994896304, 1134144800, 1272672861,
  1410480267, 1547566779, 1683932178, 1819576261, 1954498844, 2088699758, 2222178851, 2354935986, 2486971047, 2618283929,
  2748874541, 2878742807, 3007888665, 3136312066, 3264012975, 3390991370, 3517247241, 3642780590, 3767591430, 3891679787,
  4015045696, 4137689205, 4259610370, 4380809257, 4501285942, 4621040511, 4740073057, 4858383682, 4975972496, 5092839616,
  5208985167, 5324409281, 5439112097, 5553093759, 5666354417, 5778894227, 5890713351, 6001811953, 6112190204, 6221848279,
  6330786355, 6439004614, 6546503245, 6653282451, 6759342435, 6864683401, 6969305555, 7073209103, 7176394251, 7278861206,
  7380610172, 7481641359, 7581954975, 7681551226, 7780430315, 7878592443, 7976037808, 8072766605, 8168779025, 8264075255,
  8358655478, 8452519872, 8545668611, 8638101863, 8729819790, 8820822548, 8911110288, 9000683155, 9089541288, 9177684818,
  9265113868, 9351828551, 9437828971, 9523115224, 9607687395, 9691545557, 9774689774, 9857120097, 9938836567, 10019839210,
  10100128042, 10179703062, 10258564259, 10336711608, 10414145065, 10490864573, 10566870058, 10642161427, 10716738573, 10790601367,
  10863749665, 10936183300, 11007902086, 11078905817, 11149194263, 11218767172, 11287624269, 11355765254, 11423189801, 11489897558,
  11555888146, 11621161156, 11685716150, 11749552661, 11812670188, 11875068198, 11936746121, 11997703351, 12057939243, 12117453112,
  12176244232, 12234311832, 12291655094, 12348273153, 12404165092, 12459329940, 12513766669, 12567474190, 12620451349, 12672696923,
  12724209616, 12774988054, 12825030778, 12874336236, 12922902777, 12970728641, 13017811945, 13064150673, 13109742655, 13154585547,
  13198676795, 13242018521, 13284612893, 13326461959, 13367567606, 13407931766, 13447556335, 13486443892, 13524595655, 13562013451,
  13598699069, 13634654262, 13669880743, 13704380191, 13738154245, 13771204508, 13803532500, 13835139748, 13866027743, 13896197938,
  13925651747, 13954390547, 13982415628, 14009728292, 14036329801, 14062221380, 14087404214, 14111879400, 14135648046, 14158711221,
  14181069955, 14202725238, 14223678021, 14243929214, 14263479688, 14282330219, 14300481598, 14317934572, 14334689849, 14350748095,
  14366109934, 14380776623, 14394749935, 14408030234, 14420617956, 14432513378, 14443716732, 14454228323, 14464048292, 14473176734,
  14481614429, 14489361373, 14496417514, 14502782752, 14508456939, 14513439877, 14517731318, 14521331096, 14524238860, 14526454206,
  14527976679, 14528805906, 14528941321, 14528382302, 14527128315, 14525178622, 14522532869, 14519190344, 14515150124, 14510411224,
  14504972594, 14498833119, 14491991780, 14484447326, 14476198438, 14467243725, 14457581724, 14447211069, 14436130143, 14424337252,
  14411830619, 14398608650, 14384669537, 14370010984, 14354631025, 14338527505, 14321698000, 14304140303, 14285851763, 14266830020,
  14247072161, 14226575457, 14205336981, 14183353666, 14160622348, 14137139699, 14112902222, 14087906301, 14062148165, 14035623886,
  14008329381, 13980260352, 13951412501, 13921781139, 13891361368, 13860148070, 13828135890, 13795319221, 13761692194, 13727248649,
  13691982124, 13655885828, 13618952703, 13581175192, 13542545322, 13503054665, 13462694292, 13421454722, 13379325867, 13336296959,
  13292356499, 13247492071, 13201690267, 13154936537, 13107214985, 13058508124, 13008796513, 12958058307, 12906268597, 12853397685,
  12800051125, 12746236839, 12691941448, 12637145967, 12581858339, 12526075682, 12469888692, 12413123068, 12355859097, 12298093766,
  12239824023, 12181046772, 12121758876, 12061957152, 12001638375, 11940793369, 11879424722, 11817529065, 11755102982, 11692143005,
  11628645614, 11564601048, 11500011879, 11434874425, 11369184962, 11302939680, 11236128258, 11168753255, 11100810707, 11032296558,
  10963206701, 10893536959, 10823283090, 10752440777, 10680998706, 10608959351, 10536318173, 10463070553, 10389211791, 10314737106,
  10239729404, 10164257063, 10088138745, 10011384062, 9933972735, 9855899263, 9777173434, 9697774160, 9617695648, 9537027014,
  9455667066, 9373609623, 9290848409, 9207376986, 9123188799, 9038277170, 8952652397, 8866290318, 8779183811, 8691325560,
  8602726119, 8513359809, 8423218840, 8332313920, 8240618111, 8148180606, 8054954545, 7960911674, 7866042987, 7770339206,
  7673790835, 7576408984, 7478162742, 7379041827, 7279035699, 7178133477, 7076346473, 6973640672, 6870004219, 6765424925,
  6659924532, 6553473890, 6446007616, 6337566258, 6228123344, 6117641759, 6006147362, 5893579993, 5779975076, 5665258216,
  5549450613, 5432523476, 5314455983, 5195232223, 5074827923, 4953217606, 4830382374, 4706298593, 4580941764, 4454288162,
  4326305476, 4196989670, 4066285413, 3934160876, 3800582500, 3665514552, 3528918838, 3390755577, 3250981214, 3109550324,
  2966413568, 2821529500, 2674826256, 2526242037, 2375709816, 2223156070, 2068500110, 1911653510, 1752517710, 1590987148,
  1426930731, 1260207493, 1090655332, 918084662, 742272962, 562948572, 379779713, 192345920, 0]

private def c172_m0 : List Nat :=
[0, 119757031, 238926748, 357509062, 475503875, 592911080, 709730559, 825962183, 941605813, 1056661301,
  1171128484, 1285007189, 1398297231, 1510998412, 1623110522, 1734633336, 1845566618, 1955910115, 2065663562, 2174826678,
  2283399167, 2391380717, 2498771000, 2605569671, 2711776367, 2817390708, 2922412294, 3026840707, 3130675508, 3233916238,
  3336562418, 3438613544, 3540069092, 3640928511, 3741191225, 3840856634, 3939924109, 4038392992, 4136262596, 4233532203,
  4330201062, 4426268387, 4521733356, 4616595109, 4710852743, 4804505314, 4897551831, 4989991253, 5081822488, 5173044385,
  5263655733, 5353655251, 5443041586, 5531813301, 5619968867, 5707506647, 5794424876, 5880724922, 5966408134, 6051475844,
  6135929366, 6219770353, 6303000609, 6385621376, 6467633881, 6549039306, 6629838842, 6710033661, 6789624918, 6868613751,
  6947001253, 7024788525, 7101976652, 7178566700, 7254559717, 7329956707, 7404758629, 7478966479, 7552581288, 7625603960,
  7698035355, 7769876424, 7841128073, 7911791216, 7981866889, 8051355913, 8120259064, 8188577127, 8256310926, 8323461210,
  8390028707, 8456014129, 8521418169, 8586241500, 8650484807, 8714148757, 8777233966, 8839741032, 8901670565, 8963023155,
  9023799436, 9083999958, 9143625160, 9202675524, 9261151511, 9319054108, 9376383282, 9433139468, 9489323080, 9544934513,
  9599974140, 9654442315, 9708339370, 9761665618, 9814421316, 9866606734, 9918222122, 9969267707, 10019743696, 10069650274,
  10118987568, 10167755719, 10215954846, 10263585046, 10310646392, 10357138898, 10403062591, 10448417477, 10493203537, 10537420728,
  10581068984, 10624148214, 10666658303, 10708599069, 10749970348, 10790771949, 10831003655, 10870665224, 10909756387, 10948277358,
  10986228749, 11023610112, 11060421058, 11096661084, 11132329656, 11167426301, 11201950425, 11235901405, 11269279139, 11302082937,
  11334312078, 11365965808, 11397043340, 11427543853, 11457466493, 11486810470, 11515574858, 11543758695, 11571360982, 11598380788,
  11624817037, 11650668614, 11675934473, 11700613417, 11724704542, 11748206678, 11771118495, 11793438621, 11815165636, 11836298074,
  11856834542, 11876773474, 11896113255, 11914852218, 11932988640, 11950520877, 11967447094, 11983765399, 11999473840, 12014570602,
  12029053711, 12042920826, 12056169852, 12068798555, 12080804497, 12092185405, 12102938668, 12113061897, 12122552284, 12131407160,
  12139623705, 12147198993, 12154130023, 12160413670, 12166046678, 12171025702, 12175347276, 12179007814, 12182003611, 12184330796,
  12185985497, 12186963542, 12187260598, 12186872161, 12185793546, 12184019873, 12181546058, 12178366792, 12174476534, 12169869486,
  12164539643, 12158480616, 12151685693, 12144147810, 12135859515, 12126812931, 12116999708, 12106410972, 12095037284, 12082868494,
  12069893689, 12056101073, 12041477809, 12026009833, 12009681571, 11992475590, 11974372072, 11955347176, 11935937916, 11916142586,
  11895959455, 11875386783, 11854484409, 11833279579, 11811677872, 11789677484, 11767272328, 11744464828, 11721253125, 11697635338,
  11673609568, 11649169507, 11624317606, 11599051904, 11573370420, 11547271152, 11520747554, 11493792997, 11466414523, 11438619259,
  11410386594, 11381709669, 11352605031, 11323065789, 11293094482, 11262712799, 11231884965, 11200603836, 11168871904, 11136696596,
  11104065707, 11070976807, 11037427428, 11003415092, 10968937279, 10933996544, 10898590337, 10862710905, 10826355592, 10789526986,
  10752222398, 10714449749, 10676195656, 10637441133, 10598194118, 10558451728, 10518304656, 10477578598, 10436353837, 10394627358,
  10352396106, 10309656982, 10266406845, 10222642510, 10178360748, 10133552380, 10088219991, 10042360209, 9995969613, 9949044732,
  9901582044, 9853571782, 9805016516, 9755912560, 9706256185, 9656043578, 9605264414, 9553921248, 9502010111, 9449526943,
  9396467632, 9342827999, 9288603795, 9233790700, 9178377395, 9122366348, 9065753016, 9008532775, 8950700920, 8892252664,
  8833270908, 8773824025, 8713730670, 8653000451, 8591613082, 8529563057, 8466860158, 8403483289, 8339426651, 8274779354,
  8209440199, 8143402998, 8076661468, 8009209164, 7941039523, 7872145860, 7802538464, 7732193165, 7661102832, 7589260141,
  7516675638, 7443323634, 7369196329, 7294304422, 7218620964, 7142195139, 7064980077, 6986947511, 6908088424, 6828393527,
  6747853312, 6666478876, 6584239295, 6501124274, 6417123258, 6332225353, 6246441854, 6159738733, 6072104117, 5983525800,
  5894025507, 5803574069, 5712106085, 5619662083, 5526215570, 5431729409, 5336229437, 5239655470, 5142042907, 5043317326,
  4943499901, 4842561811, 4740482203, 4637245134, 4532826297, 4427200179, 4320347844, 4212245617, 4102868956, 3992194089,
  3880188656, 3766848568, 3652118438, 3535966375, 3418358754, 3299259771, 3178631152, 3056433033, 2932621766, 2807151823,
  2679973753, 2551045983, 2420296509, 2287663375, 2153079373, 2016470777, 1877756661, 1736848324, 1593646879, 1448046376,
  1299915242, 1149111915, 995473525, 838809464, 678895779, 515458660, 348162747, 176580412, 0]

private def c172_out : List Nat :=
[0, 119756975, 238926636, 357508895, 475503654, 592910805, 709730230, 825961801, 941605379, 1056660814,
  1171127945, 1285006599, 1398296591, 1510997722, 1623109782, 1734632547, 1845565779, 1955909228, 2065662627, 2174825695,
  2283398137, 2391379640, 2498769877, 2605568502, 2711775153, 2817389449, 2922410990, 3026839358, 3130674115, 3233914802,
  3336560939, 3438612023, 3540067529, 3640926906, 3741189579, 3840854947, 3939922381, 4038391224, 4136260789, 4233530357,
  4330199178, 4426266465, 4521731397, 4616593113, 4710850711, 4804503246, 4897549727, 4989989114, 5081820314, 5173042177,
  5263653491, 5353652976, 5443039278, 5531810961, 5619966494, 5707504242, 5794422440, 5880722455, 5966405637, 6051473317,
  6135926809, 6219767767, 6302997994, 6385618733, 6467631210, 6549036608, 6629836117, 6710030910, 6789622141, 6868610948,
  6946998424, 7024785672, 7101973775, 7178563799, 7254556792, 7329953759, 7404755659, 7478963487, 7552578274, 7625600924,
  7698032298, 7769873346, 7841124974, 7911788097, 7981863750, 8051352755, 8120255887, 8188573932, 8256307713, 8323457979,
  8390025459, 8456010864, 8521414887, 8586238202, 8650481493, 8714145427, 8777230621, 8839737672, 8901667190, 8963019766,
  9023796033, 9083996542, 9143621731, 9202672082, 9261148056, 9319050641, 9376379803, 9433135978, 9489319579, 9544931001,
  9599970618, 9654438783, 9708335828, 9761662067, 9814417756, 9866603165, 9918218544, 9969264121, 10019740102, 10069646673,
  10118983960, 10167752104, 10215951224, 10263581417, 10310642757, 10357135257, 10403058945, 10448413826, 10493199881, 10537417068,
  10581065320, 10624144546, 10666654631, 10708595394, 10749966670, 10790768268, 10830999971, 10870661538, 10909752699, 10948273668,
  10986225057, 11023606419, 11060417364, 11096657389, 11132325960, 11167422604, 11201946728, 11235897708, 11269275442, 11302079241,
  11334308383, 11365962115, 11397039649, 11427540164, 11457462806, 11486806785, 11515571176, 11543755016, 11571357307, 11598377116,
  11624813368, 11650664949, 11675930812, 11700609760, 11724700890, 11748203030, 11771114852, 11793434983, 11815162004, 11836294448,
  11856830922, 11876769861, 11896109649, 11914848618, 11932985047, 11950517291, 11967443515, 11983761828, 11999470277, 12014567047,
  12029050165, 12042917288, 12056166323, 12068795035, 12080800987, 12092181904, 12102935177, 12113058416, 12122548813, 12131403699,
  12139620254, 12147195553, 12154126594, 12160410252, 12166043272, 12171022307, 12175343893, 12179004443, 12182000252, 12184327449,
  12185982162, 12186960219, 12187257287, 12186868863, 12185790261, 12184016601, 12181542799, 12178363547, 12174473303, 12169866269,
  12164536440, 12158477427, 12151682518, 12144144650, 12135856370, 12126809801, 12116996594, 12106407874, 12095034202, 12082865428,
  12069890639, 12056098039, 12041474791, 12026006831, 12009678586, 11992472622, 11974369121, 11955344242, 11935934999, 11916139686,
  11895956572, 11875383917, 11854481560, 11833276747, 11811675057, 11789674687, 11767269548, 11744462065, 11721250379, 11697632610,
  11673606857, 11649166813, 11624314929, 11599049244, 11573367777, 11547268526, 11520744945, 11493790405, 11466411948, 11438616701,
  11410384053, 11381707145, 11352602524, 11323063299, 11293092009, 11262710343, 11231882526, 11200601414, 11168869499, 11136694208,
  11104063336, 11070974453, 11037425091, 11003412772, 10968934976, 10933994258, 10898588068, 10862708653, 10826353357, 10789524768,
  10752220198, 10714447566, 10676193491, 10637438985, 10598191988, 10558449615, 10518302560, 10477576519, 10436351775, 10394625313,
  10352394078, 10309654971, 10266404851, 10222640533, 10178358788, 10133550437, 10088218065, 10042358300, 9995967721, 9949042858,
  9901580187, 9853569942, 9805014693, 9755910754, 9706254396, 9656041806, 9605262659, 9553919510, 9502008390, 9449525240,
  9396465947, 9342826331, 9288602144, 9233789066, 9178375778, 9122364748, 9065751433, 9008531209, 8950699371, 8892251132,
  8833269393, 8773822527, 8713729190, 8652998988, 8591611636, 8529561629, 8466858747, 8403481896, 8339425275, 8274777996,
  8209438858, 8143401674, 8076660161, 8009207874, 7941038250, 7872144604, 7802537225, 7732191943, 7661101628, 7589258955,
  7516674469, 7443322482, 7369195194, 7294303304, 7218619864, 7142194056, 7064979011, 6986946462, 6908087393, 6828392514,
  6747852316, 6666477897, 6584238333, 6501123329, 6417122330, 6332224442, 6246440961, 6159737857, 6072103258, 5983524958,
  5894024682, 5803573262, 5712105295, 5619661310, 5526214814, 5431728670, 5336228715, 5239654765, 5142042219, 5043316655,
  4943499247, 4842561174, 4740481583, 4637244532, 4532825713, 4427199612, 4320347294, 4212245085, 4102868441, 3992193591,
  3880188176, 3766848105, 3652117992, 3535965946, 3418358343, 3299259377, 3178630776, 3056432674, 2932621424, 2807151498,
  2679973445, 2551045692, 2420296235, 2287663118, 2153079133, 2016470554, 1877756455, 1736848135, 1593646707, 1448046221,
  1299915104, 1149111794, 995473422, 838809378, 678895710, 515458608, 348162712, 176580394, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 398 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 268 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 74890821 75471370 1000000 tailC_130_1024 268 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 157058564630 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    157058564630 * 580549 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 398, (runPrimalTours 398 130 1024 60 (gsInitList180 398)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 398) (b := 130) (epsP := 1024) (s_sub_b := 268) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 74890821) (bp := 75471370) (p := 580549) (q := 1000000)
    (D := 1000000000) (A := 157058564630) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 398 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 226) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 398 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 226) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 398 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 398 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 398 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 398 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 398 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 398 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 398 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 398 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 119756974 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 398 W14_D_FIN W14_EPS_172 (runCone 398 w14OuterCone c172_out) = 119756974 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 119756974 D24 (35482370 * 35482370) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 398 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 398 398 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 398 398 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 398, (gsSchedUQ24_180 398 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 398 w14OuterStages = (runPrimalTours 398 172 W14_EPS_172 18 (runPrimalTours 398 130 W14_EPS_PRE 60 (gsInitList180 398))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 398 w14OuterStages = (runPrimalTours 398 172 44000 18 (runPrimalTours 398 130 1024 60 (gsInitList180 398))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 398 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 398) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 398) (le_refl 398)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 398) (le_refl 398)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 119756974 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 398 W14_D_FIN W14_EPS_172
            (runCone 398 w14OuterCone (gsSchedUQ24_180 398 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 398 W14_D_FIN W14_EPS_172 (runCone 398 w14OuterCone c172_out) := hmono_n
      _ = 119756974 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((119756974 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((35482370 * 35482370 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
