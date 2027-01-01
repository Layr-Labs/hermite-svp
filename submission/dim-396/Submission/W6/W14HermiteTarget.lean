import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 396` Hermite Multiplier (`gamma = 34883290 / 1000000 = 34.883290`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `119185608` (`gamma_exact = 34.883290 <= 34.883290`).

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
def W14_GAMMA_NUM : Nat := 34883290
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 17 W14_EPS_172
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
[0, 997725760, 1990399744, 2978021952, 3960592384, 4938111040, 5910577920, 6877993024, 7840356352, 8797667904,
  9749927680, 10697135680, 11639291904, 12576396352, 13508449024, 14435449920, 15357399040, 16274296384, 17186141952, 18092935744,
  18994677760, 19891368000, 20783006464, 21669593152, 22551128064, 23427611200, 24299042560, 25165422144, 26026749952, 26883025984,
  27734250240, 28580422720, 29421543424, 30257612352, 31088629504, 31914594880, 32735508480, 33551370304, 34362180352, 35167938624,
  35968645120, 36764299840, 37554902784, 38340453952, 39120953344, 39896400960, 40666796800, 41432140864, 42192433152, 42947673664,
  43697862400, 44442999360, 45183084544, 45918117952, 46648099584, 47373029440, 48092907520, 48807733824, 49517508352, 50222231104,
  50921902080, 51616521280, 52306088704, 52990604352, 53670068224, 54344480320, 55013840640, 55678149184, 56337405952, 56991610944,
  57640764160, 58284865600, 58923915264, 59557913152, 60186859264, 60810753600, 61429596160, 62043386944, 62652125952, 63255813184,
  63854448640, 64448032320, 65036564224, 65620044352, 66198472704, 66771849280, 67340174080, 67903447104, 68461668352, 69014837824,
  69562955520, 70106021440, 70644035584, 71176997952, 71704908544, 72227767360, 72745574400, 73258329664, 73766033152, 74268684864,
  74766284800, 75258832960, 75746329344, 76228773952, 76706166784, 77178507840, 77645797120, 78108034624, 78565220352, 79017354304,
  79464436480, 79906466880, 80343445504, 80775372352, 81202247424, 81624070720, 82040842240, 82452561984, 82859229952, 83260846144,
  83657410560, 84048923200, 84435384064, 84816793152, 85193150464, 85564456000, 85930709760, 86291911744, 86648061952, 86999160384,
  87345207040, 87686201920, 88022145024, 88353036352, 88678875904, 88999663680, 89315399680, 89626083904, 89931716352, 90232297024,
  90527825920, 90818303040, 91103728384, 91384101952, 91659423744, 91929693760, 92194912000, 92455078464, 92710193152, 92960256064,
  93205267200, 93445226560, 93680134144, 93909989952, 94134793984, 94354546240, 94569246720, 94778895424, 94983492352, 95183037504,
  95377530880, 95566972480, 95751362304, 95930700352, 96104986624, 96274221120, 96438403840, 96597534784, 96751613952, 96900641344,
  97044616960, 97183540800, 97317412864, 97446233152, 97570001664, 97688718400, 97802383360, 97910996544, 98014557952, 98113067584,
  98206525440, 98294931520, 98378285824, 98456588352, 98529839104, 98598038080, 98661185280, 98719280704, 98772324352, 98820316224,
  98863256320, 98901144640, 98933981184, 98961765952, 98984498944, 99002180160, 99014809600, 99022387264, 99024913152, 99022387264,
  99014809600, 99002180160, 98984498944, 98961765952, 98933981184, 98901144640, 98863256320, 98820316224, 98772324352, 98719280704,
  98661185280, 98598038080, 98529839104, 98456588352, 98378285824, 98294931520, 98206525440, 98113067584, 98014557952, 97910996544,
  97802383360, 97688718400, 97570001664, 97446233152, 97317412864, 97183540800, 97044616960, 96900641344, 96751613952, 96597534784,
  96438403840, 96274221120, 96104986624, 95930700352, 95751362304, 95566972480, 95377530880, 95183037504, 94983492352, 94778895424,
  94569246720, 94354546240, 94134793984, 93909989952, 93680134144, 93445226560, 93205267200, 92960256064, 92710193152, 92455078464,
  92194912000, 91929693760, 91659423744, 91384101952, 91103728384, 90818303040, 90527825920, 90232297024, 89931716352, 89626083904,
  89315399680, 88999663680, 88678875904, 88353036352, 88022145024, 87686201920, 87345207040, 86999160384, 86648061952, 86291911744,
  85930709760, 85564456000, 85193150464, 84816793152, 84435384064, 84048923200, 83657410560, 83260846144, 82859229952, 82452561984,
  82040842240, 81624070720, 81202247424, 80775372352, 80343445504, 79906466880, 79464436480, 79017354304, 78565220352, 78108034624,
  77645797120, 77178507840, 76706166784, 76228773952, 75746329344, 75258832960, 74766284800, 74268684864, 73766033152, 73258329664,
  72745574400, 72227767360, 71704908544, 71176997952, 70644035584, 70106021440, 69562955520, 69014837824, 68461668352, 67903447104,
  67340174080, 66771849280, 66198472704, 65620044352, 65036564224, 64448032320, 63854448640, 63255813184, 62652125952, 62043386944,
  61429596160, 60810753600, 60186859264, 59557913152, 58923915264, 58284865600, 57640764160, 56991610944, 56337405952, 55678149184,
  55013840640, 54344480320, 53670068224, 52990604352, 52306088704, 51616521280, 50921902080, 50222231104, 49517508352, 48807733824,
  48092907520, 47373029440, 46648099584, 45918117952, 45183084544, 44442999360, 43697862400, 42947673664, 42192433152, 41432140864,
  40666796800, 39896400960, 39120953344, 38340453952, 37554902784, 36764299840, 35968645120, 35167938624, 34362180352, 33551370304,
  32735508480, 31914594880, 31088629504, 30257612352, 29421543424, 28580422720, 27734250240, 26883025984, 26026749952, 25165422144,
  24299042560, 23427611200, 22551128064, 21669593152, 20783006464, 19891368000, 18994677760, 18092935744, 17186141952, 16274296384,
  15357399040, 14435449920, 13508449024, 12576396352, 11639291904, 10697135680, 9749927680, 8797667904, 7840356352, 6877993024,
  5910577920, 4938111040, 3960592384, 2978021952, 1990399744, 997725760, 0]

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
[0, 143574803, 286430049, 428565589, 569981261, 710676891, 850652291, 989907256, 1128441566, 1266254982,
  1403347284, 1539718271, 1675367758, 1810295576, 1944501573, 2077985612, 2210747577, 2342787363, 2474104879, 2604700049,
  2734572811, 2863723116, 2992150929, 3119856228, 3246839003, 3373099256, 3498637000, 3623452261, 3747545074, 3870915487,
  3993563556, 4115489347, 4236692936, 4357174409, 4476933859, 4595971388, 4714287106, 4831881130, 4948753585, 5064904603,
  5180334322, 5295042887, 5409030449, 5522297163, 5634843190, 5746668696, 5857773851, 5968158830, 6077823810, 6186768973,
  6294994508, 6402500618, 6509287505, 6615355375, 6720704433, 6825334885, 6929246937, 7032440796, 7134916666, 7236674757,
  7337715277, 7438038432, 7537644425, 7636533457, 7734705726, 7832161427, 7928900751, 8024923885, 8120231012, 8214822310,
  8308697953, 8401858109, 8494302940, 8586032602, 8677047245, 8767347015, 8856932052, 8945802486, 9033958440, 9121400027,
  9208127351, 9294140508, 9379439582, 9464024648, 9547895769, 9631052996, 9713496369, 9795225916, 9876241652, 9956543576,
  10036131677, 10115005930, 10193166291, 10270612703, 10347345092, 10423363365, 10498667415, 10573257113, 10647132315, 10720292854,
  10792738544, 10864469178, 10935484527, 11005784340, 11075368341, 11144236230, 11212387681, 11279822342, 11346539834, 11412539748,
  11477821646, 11542385061, 11606229492, 11669354405, 11731759232, 11793443365, 11854406161, 11914646934, 11974164958, 12032959462,
  12091029628, 12148374591, 12204993434, 12260885186, 12316048819, 12370483244, 12424187306, 12477159784, 12529399381, 12580904723,
  12631674351, 12681706713, 12731000158, 12779552926, 12827363134, 12874428766, 12920747652, 12966317448, 13011135600, 13055204230,
  13098525506, 13141101476, 13182934027, 13224025091, 13264376564, 13303991025, 13342869692, 13381014392, 13418426914, 13455109010,
  13491062395, 13526288747, 13560789705, 13594566872, 13627621768, 13659955920, 13691570819, 13722467918, 13752648631, 13782114334,
  13810866319, 13838905887, 13866234300, 13892852783, 13918762520, 13943964609, 13968460158, 13992250237, 14015335875, 14037718062,
  14059397749, 14080375846, 14100653224, 14120230659, 14139108941, 14157288819, 14174771000, 14191556150, 14207644893, 14223038486,
  14237738701, 14251745904, 14265060530, 14277682856, 14289613113, 14300851607, 14311398479, 14321253825, 14330418424, 14338892272,
  14346675317, 14353767459, 14360168550, 14365878392, 14370896737, 14375223419, 14378858087, 14381800337, 14384049713, 14385605844,
  14386468163, 14386636048, 14386108965, 14384886176, 14382967326, 14380351705, 14377038389, 14373026392, 14368314665, 14362902094,
  14356787659, 14349970109, 14342448125, 14334220316, 14325285219, 14315641468, 14305287446, 14294221459, 14282441730, 14269946665,
  14256734456, 14242802807, 14228149752, 14212773136, 14196670535, 14179839742, 14162278106, 14143983267, 14124952311, 14105182511,
  14084670939, 14063414528, 14041410114, 14018654369, 13995143796, 13970874779, 13945843547, 13920046171, 13893478570, 13866136444,
  13838015497, 13809111039, 13779418172, 13748931777, 13717646501, 13685556736, 13652656612, 13618939970, 13584400349, 13549030957,
  13512824736, 13475774129, 13437871163, 13399107410, 13359473941, 13318961275, 13277559324, 13235257320, 13192043764, 13147906239,
  13102831339, 13056804513, 13009809865, 12961829908, 12912845200, 12862833898, 12811771092, 12759627084, 12707007428, 12653920046,
  12600351559, 12546282982, 12491722258, 12436666505, 12381206419, 12325167699, 12268630631, 12211592204, 12154049365, 12095999018,
  12037438025, 11978363205, 11918771331, 11858653229, 11798011486, 11736842733, 11675143554, 11612910481, 11550139994, 11486822332,
  11422960067, 11358549517, 11293586957, 11228068579, 11161984061, 11095335962, 11028120318, 10960333073, 10891970119, 10823027281,
  10753500316, 10683384907, 10612669740, 10541357289, 10469443015, 10396922299, 10323790441, 10250042660, 10175761862, 10101016425,
  10025625010, 9949597230, 9872912806, 9795566238, 9717567313, 9638894943, 9559543334, 9479601604, 9398968559, 9317638020,
  9235603710, 9152859191, 9069397908, 8985213183, 8900315314, 8814680139, 8728300536, 8641169189, 8553296652, 8464657246,
  8375243181, 8285065165, 8194096259, 8102385657, 8009886500, 7916570533, 7822428750, 7727451873, 7631630406, 7534975459,
  7437456121, 7339062110, 7239782886, 7139607568, 7038547468, 6936568571, 6833659022, 6729806632, 6625033143, 6519309405,
  6412570035, 6304855581, 6196139571, 6086384890, 5975617397, 5863776932, 5750898919, 5636908962, 5521828263, 5405628030,
  5288287441, 5169790585, 5050113189, 4929229776, 4807121448, 4683764571, 4559134646, 4433207948, 4305952166, 4177363264,
  4047385911, 3915988278, 3783136806, 3648795762, 3512926951, 3375490594, 3236443135, 3095739149, 2953329297, 2809172133,
  2663195793, 2515338478, 2365533161, 2213706319, 2059777263, 1903657567, 1745248671, 1584445013, 1421115499, 1255119165,
  1086293907, 914450141, 739365345, 560767859, 378325904, 191619015, 0]

private def eVec130 : List Nat :=
[0, 13018323, 25961297, 38828423, 51619208, 64333169, 76969826, 89528707, 102009348, 114411288,
  126734081, 138977292, 151140495, 163223279, 175225241, 187145989, 198985145, 210742338, 222417209, 234009411,
  245518603, 256944459, 268286659, 279544895, 290718869, 301808291, 312812881, 323732368, 334566492, 345315001,
  355977650, 366554205, 377044441, 387448139, 397765093, 407995100, 418137968, 428193514, 438161561, 448041941,
  457834493, 467539065, 477155511, 486683693, 496123481, 505474751, 514737387, 523911280, 532996328, 541992436,
  550899514, 559717480, 568446260, 577085783, 585635988, 594096817, 602468221, 610750155, 618942580, 627045464,
  635058781, 642982510, 650816635, 658561147, 666216040, 673781317, 681256984, 688643051, 695939537, 703146462,
  710263853, 717291742, 724230164, 731079162, 737838781, 744509072, 751090088, 757581890, 763984542, 770298110,
  776522668, 782658291, 788705061, 794663062, 800532381, 806313112, 812005351, 817609198, 823124755, 828552131,
  833891437, 839142786, 844306296, 849382089, 854370290, 859271025, 864084427, 868810628, 873449767, 878001984,
  882467422, 886846227, 891138549, 895344539, 899464353, 903498147, 907446082, 911308321, 915085029, 918776374,
  922382526, 925903658, 929339946, 932691566, 935958699, 939141526, 942240233, 945255005, 948186030, 951033500,
  953797607, 956478545, 959076511, 961591704, 964024324, 966374573, 968642654, 970828774, 972933139, 974955959,
  976897444, 978757806, 980537259, 982236019, 983854302, 985392326, 986850311, 988228477, 989527048, 990746634,
  991887844, 992951281, 993937543, 994847224, 995680912, 996439192, 997122645, 997731846, 998267365, 998729771,
  999119624, 999437484, 999683904, 999859434, 999964619, 1000000000, 999966114, 999863494, 999692668, 999454162,
  999148495, 998776185, 998337745, 997833682, 997264501, 996630704, 995932788, 995171246, 994346566, 993459236,
  992509736, 991498546, 990426139, 989292987, 988099556, 986846311, 985533711, 984162214, 982732271, 981244334,
  979698847, 978096254, 976436994, 974721502, 972950212, 971123553, 969241949, 967305825, 965315600, 963271689,
  961174505, 959024459, 956821957, 954567403, 952261196, 949903735, 947495413, 945036622, 942527750, 939969182,
  937361301, 934704486, 931999112, 929245555, 926444184, 923595367, 920699470, 917756853, 914767878, 911732900,
  908652273, 905526348, 902355474, 899139997, 895880259, 892576602, 889229362, 885838876, 882405475, 878929491,
  875411250, 871851077, 868249296, 864606226, 860922185, 857197488, 853432447, 849627374, 845782575, 841898358,
  837975024, 834012874, 830012208, 825973322, 821896509, 817782061, 813630269, 809441418, 805215794, 800953681,
  796655358, 792321104, 787951196, 783545908, 779105512, 774630278, 770120474, 765576367, 760998219, 756386292,
  751740848, 747062142, 742350432, 737605972, 732829012, 728019803, 723178593, 718305629, 713401154, 708465411,
  703498641, 698501082, 693472970, 688414542, 683326030, 678207665, 673059678, 667882296, 662704914, 657527532,
  652350150, 647172768, 641995386, 636818004, 631640622, 626463240, 621285858, 616108476, 610931094, 605753712,
  600576330, 595398948, 590221566, 585044184, 579866802, 574689420, 569512038, 564334656, 559157274, 553979892,
  548802510, 543625128, 538447746, 533270364, 528092982, 522915600, 517738218, 512560836, 507383454, 502206072,
  497028690, 491851308, 486673926, 481496544, 476319162, 471141780, 465964398, 460787016, 455609634, 450432252,
  445254870, 440077488, 434900106, 429722724, 424545342, 419367960, 414190578, 409013196, 403835814, 398658432,
  393481050, 388303668, 383126286, 377948904, 372771522, 367594140, 362416758, 357239376, 352061994, 346884612,
  341707230, 336529848, 331352466, 326175084, 320997702, 315820320, 310642938, 305465556, 300288174, 295110792,
  289933410, 284756028, 279578646, 274401264, 269223882, 264046500, 258869118, 253691736, 248514354, 243336972,
  238159590, 232982208, 227804826, 222627444, 217450062, 212272680, 207095298, 201917916, 196740534, 191563152,
  186385770, 181208388, 176031006, 170853624, 165676242, 160498860, 155321478, 150144096, 144966714, 139789332,
  134611950, 129434568, 124257186, 119079804, 113902422, 108725040, 103547658, 98370276, 93192894, 88015511,
  82838128, 77660745, 72483362, 67305979, 62128596, 56951213, 51773830, 46596447, 41419064, 36241681,
  31064298, 25886915, 20709532, 15532149, 10354766, 5177383, 0]

private def u130 : List Nat :=
[0, 143574804, 286430051, 428565591, 569981264, 710676894, 850652295, 989907261, 1128441571, 1266254988,
  1403347290, 1539718278, 1675367765, 1810295584, 1944501581, 2077985621, 2210747586, 2342787373, 2474104890, 2604700060,
  2734572823, 2863723128, 2992150942, 3119856241, 3246839017, 3373099270, 3498637015, 3623452276, 3747545090, 3870915503,
  3993563573, 4115489364, 4236692953, 4357174427, 4476933877, 4595971407, 4714287125, 4831881150, 4948753605, 5064904624,
  5180334343, 5295042909, 5409030471, 5522297185, 5634843213, 5746668719, 5857773875, 5968158854, 6077823834, 6186768998,
  6294994533, 6402500644, 6509287531, 6615355401, 6720704460, 6825334912, 6929246965, 7032440824, 7134916694, 7236674786,
  7337715306, 7438038461, 7537644455, 7636533487, 7734705756, 7832161458, 7928900782, 8024923916, 8120231044, 8214822342,
  8308697985, 8401858142, 8494302973, 8586032635, 8677047279, 8767347049, 8856932086, 8945802521, 9033958475, 9121400062,
  9208127386, 9294140544, 9379439618, 9464024684, 9547895806, 9631053033, 9713496406, 9795225953, 9876241690, 9956543614,
  10036131715, 10115005968, 10193166329, 10270612742, 10347345131, 10423363404, 10498667454, 10573257153, 10647132355, 10720292894,
  10792738584, 10864469218, 10935484568, 11005784381, 11075368382, 11144236271, 11212387722, 11279822384, 11346539876, 11412539790,
  11477821688, 11542385103, 11606229534, 11669354447, 11731759275, 11793443408, 11854406204, 11914646977, 11974165001, 12032959505,
  12091029671, 12148374635, 12204993478, 12260885230, 12316048863, 12370483288, 12424187350, 12477159828, 12529399425, 12580904767,
  12631674395, 12681706758, 12731000203, 12779552971, 12827363179, 12874428811, 12920747697, 12966317493, 13011135645, 13055204275,
  13098525551, 13141101521, 13182934072, 13224025136, 13264376609, 13303991070, 13342869737, 13381014437, 13418426959, 13455109055,
  13491062440, 13526288792, 13560789750, 13594566917, 13627621813, 13659955965, 13691570864, 13722467963, 13752648676, 13782114379,
  13810866364, 13838905932, 13866234345, 13892852828, 13918762565, 13943964654, 13968460203, 13992250282, 14015335920, 14037718107,
  14059397794, 14080375891, 14100653269, 14120230704, 14139108986, 14157288864, 14174771045, 14191556195, 14207644938, 14223038531,
  14237738746, 14251745949, 14265060574, 14277682900, 14289613157, 14300851651, 14311398523, 14321253869, 14330418468, 14338892316,
  14346675361, 14353767503, 14360168594, 14365878435, 14370896780, 14375223462, 14378858130, 14381800380, 14384049756, 14385605887,
  14386468206, 14386636091, 14386109007, 14384886218, 14382967368, 14380351747, 14377038431, 14373026434, 14368314707, 14362902136,
  14356787700, 14349970150, 14342448166, 14334220357, 14325285260, 14315641509, 14305287487, 14294221499, 14282441770, 14269946705,
  14256734496, 14242802847, 14228149792, 14212773175, 14196670574, 14179839781, 14162278145, 14143983306, 14124952350, 14105182549,
  14084670977, 14063414566, 14041410152, 14018654407, 13995143833, 13970874816, 13945843584, 13920046208, 13893478607, 13866136481,
  13838015533, 13809111075, 13779418208, 13748931813, 13717646537, 13685556771, 13652656647, 13618940005, 13584400384, 13549030992,
  13512824770, 13475774163, 13437871197, 13399107444, 13359473974, 13318961308, 13277559357, 13235257353, 13192043797, 13147906271,
  13102831371, 13056804545, 13009809897, 12961829939, 12912845231, 12862833929, 12811771123, 12759627115, 12707007458, 12653920076,
  12600351589, 12546283012, 12491722287, 12436666534, 12381206448, 12325167728, 12268630659, 12211592232, 12154049393, 12095999046,
  12037438053, 11978363232, 11918771358, 11858653256, 11798011513, 11736842759, 11675143580, 11612910507, 11550140020, 11486822357,
  11422960092, 11358549542, 11293586982, 11228068603, 11161984085, 11095335986, 11028120342, 10960333097, 10891970142, 10823027304,
  10753500339, 10683384930, 10612669762, 10541357311, 10469443037, 10396922321, 10323790462, 10250042681, 10175761883, 10101016446,
  10025625031, 9949597250, 9872912826, 9795566258, 9717567333, 9638894962, 9559543353, 9479601623, 9398968578, 9317638038,
  9235603728, 9152859209, 9069397926, 8985213201, 8900315331, 8814680156, 8728300553, 8641169206, 8553296668, 8464657262,
  8375243197, 8285065181, 8194096274, 8102385672, 8009886515, 7916570548, 7822428764, 7727451887, 7631630420, 7534975473,
  7437456135, 7339062123, 7239782899, 7139607581, 7038547481, 6936568583, 6833659034, 6729806644, 6625033155, 6519309416,
  6412570046, 6304855592, 6196139582, 6086384901, 5975617407, 5863776942, 5750898929, 5636908972, 5521828272, 5405628039,
  5288287450, 5169790594, 5050113197, 4929229784, 4807121456, 4683764579, 4559134653, 4433207955, 4305952173, 4177363271,
  4047385918, 3915988284, 3783136812, 3648795768, 3512926957, 3375490599, 3236443140, 3095739154, 2953329302, 2809172137,
  2663195797, 2515338482, 2365533165, 2213706323, 2059777266, 1903657570, 1745248674, 1584445016, 1421115501, 1255119167,
  1086293909, 914450143, 739365346, 560767860, 378325905, 191619016, 0]

private def c172_m0 : List Nat :=
[0, 119185657, 237783813, 355794361, 473217183, 590052150, 706299124, 821957955, 937028482, 1051510531,
  1165403917, 1278708442, 1391423896, 1503550054, 1615086680, 1726033521, 1836390312, 1946156772, 2055332605, 2163917500,
  2271911128, 2379313143, 2486123184, 2592340869, 2697965800, 2802997557, 2907435702, 3011279777, 3114529302, 3217183773,
  3319242665, 3420705429, 3521571488, 3621840242, 3721511062, 3820583290, 3919056239, 4016929192, 4114201397, 4210872068,
  4306940383, 4402405481, 4497266461, 4591522378, 4685172240, 4778215008, 4870649589, 4962474832, 5053689526, 5144292390,
  5234282071, 5323657132, 5412416044, 5500557170, 5588078746, 5674982139, 5761268698, 5846939755, 5931996623, 6016440957,
  6100274559, 6183498673, 6266114525, 6348123297, 6429526180, 6510324346, 6590518950, 6670111130, 6749101979, 6827492599,
  6905284073, 6982477468, 7059073832, 7135074169, 7210479439, 7285290637, 7359508793, 7433134813, 7506169556, 7578613973,
  7650468969, 7721735460, 7792414481, 7862506853, 7932013352, 8000934763, 8069271910, 8137025542, 8204196387, 8270785157,
  8336792545, 8402219224, 8467065880, 8531333178, 8595021735, 8658132150, 8720665031, 8782620970, 8844000599, 8904804470,
  8965033021, 9024686733, 9083766069, 9142272015, 9200204538, 9257564073, 9314351034, 9370565816, 9426208792, 9481280316,
  9535780720, 9589710317, 9643069364, 9695858131, 9748076868, 9799725803, 9850805142, 9901315070, 9951255714, 10000627215,
  10049429692, 10097663241, 10145327936, 10192423791, 10238950834, 10284909070, 10330298480, 10375119021, 10419370627, 10463053207,
  10506166645, 10548710761, 10590685390, 10632090341, 10672925397, 10713190316, 10752884829, 10792009150, 10830563891, 10868548604,
  10905962901, 10942806277, 10979078199, 11014778194, 11049905668, 11084459998, 11118441082, 11151848231, 11184680723, 11216937804,
  11248618687, 11279722551, 11310248542, 11340195870, 11369563609, 11398350797, 11426556435, 11454179592, 11481219191, 11507674119,
  11533543328, 11558825623, 11583520099, 11607625586, 11631140754, 11654064231, 11676394597, 11698130386, 11719270205, 11739812488,
  11759755620, 11779097934, 11797837708, 11815973296, 11833502864, 11850424520, 11866736312, 11882436425, 11897522886, 11911993352,
  11925845730, 11939077785, 11951687079, 11963671338, 11975027953, 11985754534, 11995848272, 12005306500, 12014126396, 12022305036,
  12029839418, 12036726417, 12042962777, 12048545153, 12053470079, 12057733969, 12061333118, 12064263655, 12066521708, 12068103105,
  12069003512, 12069218427, 12068743164, 12067572843, 12065702380, 12063126466, 12059839560, 12055835864, 12051109373, 12045653698,
  12039462127, 12032527596, 12024842654, 12016399422, 12007189552, 11997204169, 11986433833, 11974868396, 11962496944, 11949307680,
  11935287768, 11920423144, 11904698234, 11888095605, 11870595439, 11852173896, 11833367988, 11814176011, 11794596233, 11774626914,
  11754327893, 11733726415, 11712728060, 11691331025, 11669529221, 11647325074, 11624716723, 11601702289, 11578279871, 11554443162,
  11530194613, 11505532264, 11480454132, 11454958216, 11429037971, 11402686766, 11375911645, 11348719734, 11321090421, 11293016848,
  11264515563, 11235579673, 11206211718, 11176433388, 11146208907, 11115531131, 11084402551, 11052830596, 11020803060, 10988317513,
  10955371486, 10921962502, 10888088042, 10853750659, 10818947805, 10783671726, 10747919766, 10711694513, 10674993278, 10637823982,
  10600173242, 10562022071, 10523378409, 10484239372, 10444695652, 10404572946, 10363951537, 10322828411, 10281200511, 10239064740,
  10196417956, 10153256974, 10109578564, 10065373549, 10020644512, 9975388082, 9929600838, 9883279310, 9836419974, 9789013065,
  9741061151, 9692560547, 9643507524, 9593898270, 9543722458, 9492982644, 9441674859, 9389795044, 9337339086, 9284302805,
  9230681954, 9176472211, 9121662258, 9066254563, 9010244583, 8953627694, 8896399191, 8838554288, 8780175885, 8721332355,
  8661842353, 8601715486, 8540931470, 8479484798, 8417385251, 8354611735, 8291158450, 8227114506, 8162378704, 8096944856,
  8030806678, 7963957727, 7896391438, 7828101127, 7759097083, 7689355136, 7618868156, 7547628818, 7475647668, 7402899016,
  7329375063, 7255086508, 7180006403, 7104183930, 7027572220, 6950143006, 6871887272, 6792795728, 6712858866, 6632087783,
  6550451554, 6467939885, 6384542221, 6300247668, 6215067522, 6128967753, 6041936489, 5953961525, 5865064585, 5775216500,
  5684351869, 5592511220, 5499668059, 5405785251, 5310888631, 5214918016, 5117908805, 5019786576, 4920572503, 4820237765,
  4718761509, 4616127793, 4512312309, 4407289544, 4301040562, 4193541688, 4084768379, 3974696865, 3863294785, 3750558050,
  3636431272, 3520882561, 3403878293, 3285382662, 3165357396, 3043762630, 2920554716, 2795688126, 2669113408, 2540788990,
  2410642869, 2278613087, 2144632437, 2008627193, 1870516429, 1730211444, 1587613352, 1442616201, 1295088419, 1144888445,
  991853408, 835792700, 676482367, 513648601, 346956041, 175977059, 0]

private def c172_out : List Nat :=
[0, 119185610, 237783720, 355794223, 473217000, 590051922, 706298851, 821957638, 937028121, 1051510126,
  1165403469, 1278707951, 1391423362, 1503549478, 1615086062, 1726032862, 1836389612, 1946156032, 2055331825, 2163916680,
  2271910268, 2379312244, 2486122246, 2592339893, 2697964786, 2802996506, 2907434614, 3011278652, 3114528140, 3217182575,
  3319241432, 3420704160, 3521570184, 3621838903, 3721509689, 3820581883, 3919054799, 4016927718, 4114199890, 4210870529,
  4306938812, 4402403879, 4497264828, 4591520714, 4685170546, 4778213284, 4870647835, 4962473049, 5053687714, 5144290550,
  5234280203, 5323655237, 5412414121, 5500555220, 5588076769, 5674980135, 5761266668, 5846937699, 5931994542, 6016438851,
  6100272429, 6183496519, 6266112347, 6348121096, 6429523956, 6510322100, 6590516682, 6670108840, 6749099667, 6827490265,
  6905281718, 6982475092, 7059071436, 7135071753, 7210477003, 7285288181, 7359506318, 7433132319, 7506167044, 7578611443,
  7650466422, 7721732895, 7792411899, 7862504255, 7932010738, 8000932133, 8069269265, 8137022881, 8204193712, 8270782468,
  8336789842, 8402216507, 8467063149, 8531330434, 8595018978, 8658129380, 8720662249, 8782618176, 8843997793, 8904801652,
  8965030191, 9024683892, 9083763217, 9142269152, 9200201665, 9257561190, 9314348142, 9370562914, 9426205881, 9481277396,
  9535777792, 9589707381, 9643066420, 9695855180, 9748073909, 9799722836, 9850802168, 9901312089, 9951252726, 10000624220,
  10049426691, 10097660234, 10145324924, 10192420774, 10238947812, 10284906043, 10330295448, 10375115985, 10419367587, 10463050163,
  10506163598, 10548707711, 10590682337, 10632087285, 10672922339, 10713187256, 10752881767, 10792006087, 10830560826, 10868545538,
  10905959834, 10942803209, 10979075131, 11014775125, 11049902599, 11084456929, 11118438014, 11151845163, 11184677655, 11216934737,
  11248615621, 11279719486, 11310245478, 11340192807, 11369560548, 11398347738, 11426553379, 11454176538, 11481216140, 11507671071,
  11533540284, 11558822582, 11583517062, 11607622552, 11631137724, 11654061205, 11676391576, 11698127370, 11719267194, 11739809483,
  11759752621, 11779094940, 11797834719, 11815970313, 11833499887, 11850421550, 11866733348, 11882433468, 11897519936, 11911990409,
  11925842794, 11939074856, 11951684157, 11963668424, 11975025046, 11985751635, 11995845382, 12005303618, 12014123523, 12022302171,
  12029836561, 12036723569, 12042959938, 12048542323, 12053467259, 12057731159, 12061330318, 12064260865, 12066518928, 12068100335,
  12069000753, 12069215679, 12068740427, 12067570117, 12065699665, 12063123763, 12059836868, 12055833184, 12051106705, 12045651042,
  12039459483, 12032524964, 12024840034, 12016396814, 12007186956, 11997201585, 11986431262, 11974865838, 11962494399, 11949305149,
  11935285251, 11920420641, 11904695745, 11888093130, 11870592978, 11852171449, 11833365555, 11814173592, 11794593828, 11774624523,
  11754325516, 11733724053, 11712725712, 11691328691, 11669526902, 11647322769, 11624714433, 11601700013, 11578277610, 11554440915,
  11530192380, 11505530045, 11480451927, 11454956025, 11429035794, 11402684604, 11375909497, 11348717600, 11321088302, 11293014744,
  11264513473, 11235577598, 11206209657, 11176431341, 11146206874, 11115529112, 11084400547, 11052828606, 11020801084, 10988315551,
  10955369539, 10921960570, 10888086124, 10853748755, 10818945915, 10783669850, 10747917904, 10711692665, 10674991444, 10637822162,
  10600171436, 10562020280, 10523376632, 10484237609, 10444693903, 10404571211, 10363949817, 10322826705, 10281198820, 10239063063,
  10196416293, 10153255325, 10109576930, 10065371929, 10020642907, 9975386492, 9929599263, 9883277749, 9836418428, 9789011533,
  9741059633, 9692559044, 9643506035, 9593896795, 9543720997, 9492981197, 9441673427, 9389793626, 9337337682, 9284301416,
  9230680579, 9176470851, 9121660912, 9066253232, 9010243267, 8953626393, 8896397905, 8838553016, 8780174627, 8721331111,
  8661841123, 8601714271, 8540930269, 8479483611, 8417384078, 8354610576, 8291157305, 8227113375, 8162377587, 8096943753,
  8030805590, 7963956653, 7896390379, 7828100082, 7759096053, 7689354121, 7618867155, 7547627831, 7475646695, 7402898058,
  7329374120, 7255085579, 7180005488, 7104183030, 7027571334, 6950142135, 6871886415, 6792794885, 6712858037, 6632086968,
  6550450754, 6467939100, 6384541451, 6300246912, 6215066780, 6128967025, 6041935775, 5953960825, 5865063899, 5775215828,
  5684351211, 5592510576, 5499667430, 5405784636, 5310888031, 5214917430, 5117908233, 5019786019, 4920571960, 4820237237,
  4718760995, 4616127293, 4512311823, 4407289072, 4301040104, 4193541244, 4084767949, 3974696449, 3863294383, 3750557662,
  3636430898, 3520882202, 3403877948, 3285382332, 3165357080, 3043762328, 2920554428, 2795687852, 2669113149, 2540788746,
  2410642639, 2278612872, 2144632237, 2008627008, 1870516259, 1730211289, 1587613211, 1442616074, 1295088307, 1144888347,
  991853324, 835792630, 676482311, 513648559, 346956013, 175977045, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 396 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 266 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 74466282 75043540 1000000 tailC_130_1024 266 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 155697723155 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    155697723155 * 577258 ^ 40 ≤ 45 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 45 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 396, (runPrimalTours 396 130 1024 40 (gsInitList180 396)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 396) (b := 130) (epsP := 1024) (s_sub_b := 266) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 74466282) (bp := 75043540) (p := 577258) (q := 1000000)
    (D := 1000000000) (A := 155697723155) (B := 45) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 396 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 224) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 396 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 224) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 396 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 396 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 396 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 396 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 396 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 396 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 396 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 396 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 119185608 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 396 W14_D_FIN W14_EPS_172 (runCone 396 w14OuterCone c172_out) = 119185608 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 119185608 D24 (34883290 * 34883290) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 396 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 396 396 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 396 396 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 396, (gsSchedUQ24_180 396 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 396 w14OuterStages = (runPrimalTours 396 172 W14_EPS_172 17 (runPrimalTours 396 130 W14_EPS_PRE 40 (gsInitList180 396))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 396 w14OuterStages = (runPrimalTours 396 172 44000 17 (runPrimalTours 396 130 1024 40 (gsInitList180 396))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 396 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 396) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 396) (le_refl 396)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 396) (le_refl 396)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 119185608 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 396 W14_D_FIN W14_EPS_172
            (runCone 396 w14OuterCone (gsSchedUQ24_180 396 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 396 W14_D_FIN W14_EPS_172 (runCone 396 w14OuterCone c172_out) := hmono_n
      _ = 119185608 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((119185608 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((34883290 * 34883290 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
