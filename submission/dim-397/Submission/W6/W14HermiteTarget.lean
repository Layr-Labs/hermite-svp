import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 397` Hermite Multiplier (`gamma = 35181580 / 1000000 = 35.181580`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `119471315` (`gamma_exact = 35.181580 <= 35.181580`).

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
def W14_GAMMA_NUM : Nat := 35181580
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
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
[0, 1000251648, 1995451520, 2985599616, 3970695936, 4950740480, 5925733248, 6895674240, 7860563456, 8820400896,
  9775186560, 10724920448, 11669602560, 12609232896, 13543811456, 14473338240, 15397813248, 16317236480, 17231607936, 18140927616,
  19045195520, 19944411648, 20838576000, 21727688576, 22611749376, 23490758400, 24364715648, 25233621120, 26097474816, 26956276736,
  27810026880, 28658725248, 29502371840, 30340966656, 31174509696, 32003000960, 32826440448, 33644828160, 34458164096, 35266448256,
  36069680640, 36867861248, 37660990080, 38449067136, 39232092416, 40010065920, 40782987648, 41550857600, 42313675776, 43071442176,
  43824156800, 44571819648, 45314430720, 46051990016, 46784497536, 47511953280, 48234357248, 48951709440, 49664009856, 50371258496,
  51073455360, 51770600448, 52462693760, 53149735296, 53831725056, 54508663040, 55180549248, 55847383680, 56509166336, 57165897216,
  57817576320, 58464203648, 59105779200, 59742302976, 60373774976, 61000195200, 61621563648, 62237880320, 62849145216, 63455358336,
  64056519680, 64652629248, 65243687040, 65829693056, 66410647296, 66986549760, 67557400448, 68123199360, 68683946496, 69239641856,
  69790285440, 70335877248, 70876417280, 71411905536, 71942342016, 72467726720, 72988059648, 73503340800, 74013570176, 74518747776,
  75018873600, 75513947648, 76003969920, 76488940416, 76968859136, 77443726080, 77913541248, 78378304640, 78838016256, 79292676096,
  79742284160, 80186840448, 80626344960, 81060797696, 81490198656, 81914547840, 82333845248, 82748090880, 83157284736, 83561426816,
  83960517120, 84354555648, 84743542400, 85127477376, 85506360576, 85880192000, 86248971648, 86612699520, 86971375616, 87324999936,
  87673572480, 88017093248, 88355562240, 88688979456, 89017344896, 89340658560, 89658920448, 89972130560, 90280288896, 90583395456,
  90881450240, 91174453248, 91462404480, 91745303936, 92023151616, 92295947520, 92563691648, 92826384000, 93084024576, 93336613376,
  93584150400, 93826635648, 94064069120, 94296450816, 94523780736, 94746058880, 94963285248, 95175459840, 95382582656, 95584653696,
  95781672960, 95973640448, 96160556160, 96342420096, 96519232256, 96690992640, 96857701248, 97019358080, 97175963136, 97327516416,
  97474017920, 97615467648, 97751865600, 97883211776, 98009506176, 98130748800, 98246939648, 98358078720, 98464166016, 98565201536,
  98661185280, 98752117248, 98837997440, 98918825856, 98994602496, 99065327360, 99131000448, 99191621760, 99247191296, 99297709056,
  99343175040, 99383589248, 99418951680, 99449262336, 99474521216, 99494728320, 99509883648, 99519987200, 99525038976, 99525038976,
  99519987200, 99509883648, 99494728320, 99474521216, 99449262336, 99418951680, 99383589248, 99343175040, 99297709056, 99247191296,
  99191621760, 99131000448, 99065327360, 98994602496, 98918825856, 98837997440, 98752117248, 98661185280, 98565201536, 98464166016,
  98358078720, 98246939648, 98130748800, 98009506176, 97883211776, 97751865600, 97615467648, 97474017920, 97327516416, 97175963136,
  97019358080, 96857701248, 96690992640, 96519232256, 96342420096, 96160556160, 95973640448, 95781672960, 95584653696, 95382582656,
  95175459840, 94963285248, 94746058880, 94523780736, 94296450816, 94064069120, 93826635648, 93584150400, 93336613376, 93084024576,
  92826384000, 92563691648, 92295947520, 92023151616, 91745303936, 91462404480, 91174453248, 90881450240, 90583395456, 90280288896,
  89972130560, 89658920448, 89340658560, 89017344896, 88688979456, 88355562240, 88017093248, 87673572480, 87324999936, 86971375616,
  86612699520, 86248971648, 85880192000, 85506360576, 85127477376, 84743542400, 84354555648, 83960517120, 83561426816, 83157284736,
  82748090880, 82333845248, 81914547840, 81490198656, 81060797696, 80626344960, 80186840448, 79742284160, 79292676096, 78838016256,
  78378304640, 77913541248, 77443726080, 76968859136, 76488940416, 76003969920, 75513947648, 75018873600, 74518747776, 74013570176,
  73503340800, 72988059648, 72467726720, 71942342016, 71411905536, 70876417280, 70335877248, 69790285440, 69239641856, 68683946496,
  68123199360, 67557400448, 66986549760, 66410647296, 65829693056, 65243687040, 64652629248, 64056519680, 63455358336, 62849145216,
  62237880320, 61621563648, 61000195200, 60373774976, 59742302976, 59105779200, 58464203648, 57817576320, 57165897216, 56509166336,
  55847383680, 55180549248, 54508663040, 53831725056, 53149735296, 52462693760, 51770600448, 51073455360, 50371258496, 49664009856,
  48951709440, 48234357248, 47511953280, 46784497536, 46051990016, 45314430720, 44571819648, 43824156800, 43071442176, 42313675776,
  41550857600, 40782987648, 40010065920, 39232092416, 38449067136, 37660990080, 36867861248, 36069680640, 35266448256, 34458164096,
  33644828160, 32826440448, 32003000960, 31174509696, 30340966656, 29502371840, 28658725248, 27810026880, 26956276736, 26097474816,
  25233621120, 24364715648, 23490758400, 22611749376, 21727688576, 20838576000, 19944411648, 19045195520, 18140927616, 17231607936,
  16317236480, 15397813248, 14473338240, 13543811456, 12609232896, 11669602560, 10724920448, 9775186560, 8820400896, 7860563456,
  6895674240, 5925733248, 4950740480, 3970695936, 2985599616, 1995451520, 1000251648, 0]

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
[0, 143930762, 287142104, 429633889, 571405967, 712458178, 852790347, 992402285, 1131293788, 1269464636,
  1406914591, 1543643432, 1679650957, 1814936982, 1949501339, 2083343874, 2216464451, 2348862955, 2480539280, 2611493335,
  2741725044, 2871234344, 3000021188, 3128085540, 3255427377, 3382046690, 3507943481, 3633117764, 3757569563, 3881298915,
  4004305866, 4126590473, 4248152803, 4368992931, 4489110942, 4608506930, 4727180997, 4845133253, 4962363816, 5078872810,
  5194660367, 5309726625, 5424071729, 5537695829, 5650599082, 5762781648, 5874243693, 5984985387, 6095006904, 6204308422,
  6312890123, 6420752197, 6527894845, 6634318271, 6740022679, 6845008276, 6949275266, 7052823857, 7155654254, 7257766663,
  7359161292, 7459838350, 7559798043, 7659040575, 7757566146, 7855374954, 7952467193, 8048843055, 8144502727, 8239446393,
  8333674230, 8427186412, 8519983106, 8612064475, 8703430676, 8794081858, 8884018167, 8973239742, 9061746714, 9149539206,
  9236617331, 9322981194, 9408630889, 9493566502, 9577788107, 9661295767, 9744089533, 9826169445, 9907535531, 9988187805,
  10068126268, 10147350908, 10225861699, 10303658599, 10380741549, 10457110476, 10532765288, 10607705876, 10681932113, 10755443853,
  10828240930, 10900323159, 10971690332, 11042342220, 11112278571, 11181499110, 11250003537, 11317791526, 11384862726, 11451216756,
  11516853208, 11581771645, 11645971598, 11709452568, 11772214020, 11834255385, 11895576057, 11956175391, 12016052703, 12075207265,
  12133638307, 12191345011, 12248326512, 12304581894, 12360110185, 12414910356, 12468981319, 12522321920, 12574930936, 12626807071,
  12677948951, 12728355117, 12778024017, 12826954001, 12875143307, 12922590054, 12969292224, 13015247649, 13060453984, 13104908674,
  13148613842, 13191571657, 13233784166, 13275253255, 13315980857, 13355968868, 13395219867, 13433735073, 13471516312, 13508565373,
  13544884008, 13580473932, 13615336822, 13649474318, 13682888023, 13715579457, 13747550148, 13778801586, 13809335223, 13839152474,
  13868254716, 13896643240, 13924319346, 13951284298, 13977539319, 14003085595, 14027924223, 14052056311, 14075482928, 14098205104,
  14120223829, 14141540054, 14162154690, 14182068606, 14201282580, 14219797401, 14237613817, 14254732537, 14271154226, 14286879507,
  14301909638, 14316246392, 14329890133, 14342841298, 14355100162, 14366666958, 14377541991, 14387725402, 14397217286, 14406018423,
  14414128809, 14421548392, 14428277073, 14434314702, 14439661082, 14444315966, 14448279186, 14451550392, 14454129181, 14456015096,
  14457207765, 14457706623, 14457511047, 14456620502, 14455034251, 14452751940, 14449772857, 14446096079, 14441720621, 14436645433,
  14430869401, 14424391504, 14417210493, 14409325047, 14400733776, 14391435217, 14381428004, 14370710521, 14359281072, 14347137882,
  14334279355, 14320703684, 14306408574, 14291392057, 14275651979, 14259185916, 14241991662, 14224066564, 14205408263, 14186013846,
  14165880585, 14145005551, 14123385678, 14101017802, 14077898595, 14054024560, 14029392081, 14003997388, 13977836551, 13950905488,
  13923199901, 13894715492, 13865447573, 13835391245, 13804541389, 13772892651, 13740439424, 13707175839, 13673095736, 13638192653,
  13602459799, 13565890116, 13528476048, 13490209620, 13451082405, 13411085474, 13370209346, 13328443933, 13285778467, 13242201450,
  13197700464, 13152262102, 13105871815, 13058513705, 13010170286, 12960822117, 12910447354, 12859021086, 12806513617, 12753530499,
  12700079655, 12646147706, 12591715668, 12536791482, 12481372267, 12425548719, 12369146537, 12312246008, 12254844119, 12196937818,
  12138524010, 12079599556, 12020161275, 11960205940, 11899724376, 11838719171, 11777186957, 11715124316, 11652527781, 11589393833,
  11525712709, 11461486982, 11396712971, 11331386950, 11265505111, 11199057131, 11132045571, 11064466466, 10996315760, 10927589345,
  10858283046, 10788392619, 10717913749, 10646835121, 10575159208, 10502881472, 10429997294, 10356501975, 10282390732, 10207746472,
  10132637573, 10056882697, 9980491456, 9903443571, 9825733542, 9747371156, 9668335325, 9588620255, 9508315063, 9427318557,
  9345624556, 9263226784, 9180118804, 9096294059, 9011745873, 8926484543, 8840485906, 8753742841, 8666248032, 8578012034,
  8489009167, 8399231640, 8308690162, 8217357795, 8125283732, 8032421114, 7938741685, 7844236440, 7748896101, 7652711172,
  7555692763, 7457809963, 7359052491, 7259409805, 7158871026, 7057447464, 6955105106, 6851832096, 6747616245, 6642479294,
  6536392094, 6429289262, 6321211347, 6212131875, 6102013732, 5990882777, 5878678850, 5765437375, 5651083957, 5535639797,
  5419076103, 5301372052, 5182511735, 5062470878, 4941224003, 4818752214, 4695031876, 4570038489, 4443748329, 4316129085,
  4187176721, 4056835906, 3925074811, 3791859878, 3657155373, 3520923101, 3383123282, 3243712362, 3102644914, 2959871601,
  2815350975, 2669011174, 2520790398, 2370621619, 2218431316, 2064138799, 1907655642, 1748883284, 1587716165, 1424023190,
  1257663395, 1088474676, 916267448, 740819191, 561858243, 379052827, 191982476, 0]

private def eVec130 : List Nat :=
[0, 12970254, 25865856, 38686312, 51431134, 64099839, 76691954, 89207009, 101644543, 114004100,
  126285231, 138487499, 150610478, 162653752, 174616919, 186499584, 198301367, 210021896, 221660809, 233217756,
  244692397, 256084401, 267393449, 278619229, 289761441, 300819793, 311794005, 322683802, 333488922, 344209111,
  354844123, 365393721, 375857678, 386235774, 396527799, 406733549, 416852830, 426885457, 436831250, 446690040,
  456461663, 466145965, 475742798, 485252022, 494673505, 504007120, 513252750, 522410284, 531479616, 540460649,
  549353293, 558157462, 566873080, 575500075, 584038382, 592487942, 600848703, 609120618, 617303647, 625397755,
  633402913, 641319099, 649146293, 656884485, 664533668, 672093841, 679565007, 686947176, 694240363, 701444587,
  708559873, 715586249, 722523750, 729372414, 736132286, 742803414, 749385849, 755879649, 762284876, 768601595,
  774829877, 780969795, 787021427, 792984856, 798860168, 804647454, 810346806, 815958323, 821482106, 826918261,
  832266895, 837528121, 842702055, 847788815, 852788524, 857701307, 862527293, 867266614, 871919406, 876485805,
  880965954, 885359997, 889668079, 893890352, 898026968, 902078081, 906043851, 909924437, 913720003, 917430714,
  921056739, 924598248, 928055414, 931428412, 934717421, 937922620, 941044191, 944082319, 947037189, 949908991,
  952697914, 955404151, 958027897, 960569348, 963028701, 965406158, 967701919, 969916188, 972049170, 974101073,
  976072104, 977962475, 979772395, 981502079, 983151741, 984721598, 986211866, 987622765, 988954515, 990207337,
  991381838, 992478622, 993498285, 994441421, 995308619, 996100462, 996817531, 997460401, 998029642, 998525821,
  998949500, 999301236, 999581583, 999791090, 999930302, 999999760, 1000000000, 999931555, 999794953, 999590718,
  999319370, 998981427, 998577400, 998107797, 997573123, 996973878, 996310560, 995583660, 994793669, 993941071,
  993026348, 992049978, 991012435, 989914190, 988755709, 987537457, 986259892, 984923470, 983528646, 982075868,
  980565581, 978998229, 977374249, 975694079, 973958149, 972166889, 970320725, 968420079, 966465369, 964457012,
  962395421, 960281004, 958114169, 955895319, 953624853, 951303168, 948930660, 946507718, 944034730, 941512082,
  938940156, 936319330, 933649981, 930932482, 928167204, 925354513, 922494775, 919588351, 916635602, 913636882,
  910592546, 907502944, 904368425, 901189334, 897966015, 894698806, 891388047, 888034072, 884637213, 881197800,
  877716161, 874192620, 870627500, 867021120, 863373798, 859685850, 855957586, 852189318, 848381354, 844533998,
  840647553, 836722321, 832758599, 828756685, 824716870, 820639448, 816524707, 812372935, 808184416, 803959432,
  799698265, 795401193, 791068492, 786700436, 782297297, 777859345, 773386847, 768880070, 764339277, 759764729,
  755156687, 750515408, 745841148, 741134160, 736394696, 731623006, 726819338, 721983938, 717117050, 712218916,
  707289777, 702329870, 697339433, 692318701, 687267906, 682187281, 677077053, 671937451, 666768702, 661599953,
  656431204, 651262455, 646093706, 640924957, 635756208, 630587459, 625418710, 620249961, 615081212, 609912463,
  604743714, 599574965, 594406216, 589237467, 584068718, 578899969, 573731220, 568562471, 563393722, 558224973,
  553056224, 547887475, 542718726, 537549977, 532381228, 527212479, 522043730, 516874981, 511706232, 506537483,
  501368734, 496199985, 491031236, 485862487, 480693738, 475524989, 470356240, 465187491, 460018742, 454849993,
  449681244, 444512495, 439343746, 434174997, 429006248, 423837499, 418668750, 413500000, 408331250, 403162500,
  397993750, 392825000, 387656250, 382487500, 377318750, 372150000, 366981250, 361812500, 356643750, 351475000,
  346306250, 341137500, 335968750, 330800000, 325631250, 320462500, 315293750, 310125000, 304956250, 299787500,
  294618750, 289450000, 284281250, 279112500, 273943750, 268775000, 263606250, 258437500, 253268750, 248100000,
  242931250, 237762500, 232593750, 227425000, 222256250, 217087500, 211918750, 206750000, 201581250, 196412500,
  191243750, 186075000, 180906250, 175737500, 170568750, 165400000, 160231250, 155062500, 149893750, 144725000,
  139556250, 134387500, 129218750, 124050000, 118881250, 113712500, 108543750, 103375000, 98206250, 93037500,
  87868750, 82700000, 77531250, 72362500, 67193750, 62025000, 56856250, 51687500, 46518750, 41350000,
  36181250, 31012500, 25843750, 20675000, 15506250, 10337500, 5168750, 0]

private def u130 : List Nat :=
[0, 143930763, 287142106, 429633891, 571405970, 712458182, 852790351, 992402290, 1131293794, 1269464642,
  1406914598, 1543643439, 1679650965, 1814936991, 1949501348, 2083343884, 2216464461, 2348862966, 2480539292, 2611493347,
  2741725057, 2871234357, 3000021202, 3128085554, 3255427392, 3382046706, 3507943497, 3633117781, 3757569580, 3881298933,
  4004305884, 4126590492, 4248152822, 4368992951, 4489110962, 4608506951, 4727181018, 4845133275, 4962363838, 5078872833,
  5194660390, 5309726649, 5424071753, 5537695854, 5650599107, 5762781674, 5874243719, 5984985414, 6095006931, 6204308450,
  6312890151, 6420752225, 6527894874, 6634318300, 6740022709, 6845008306, 6949275297, 7052823888, 7155654285, 7257766695,
  7359161324, 7459838383, 7559798076, 7659040608, 7757566180, 7855374988, 7952467227, 8048843090, 8144502762, 8239446429,
  8333674266, 8427186448, 8519983143, 8612064512, 8703430713, 8794081896, 8884018205, 8973239780, 9061746753, 9149539245,
  9236617370, 9322981234, 9408630929, 9493566542, 9577788147, 9661295808, 9744089574, 9826169486, 9907535573, 9988187847,
  10068126310, 10147350950, 10225861742, 10303658642, 10380741592, 10457110519, 10532765332, 10607705920, 10681932157, 10755443897,
  10828240975, 10900323204, 10971690377, 11042342265, 11112278616, 11181499156, 11250003583, 11317791572, 11384862772, 11451216802,
  11516853255, 11581771692, 11645971645, 11709452615, 11772214067, 11834255432, 11895576105, 11956175439, 12016052751, 12075207313,
  12133638355, 12191345059, 12248326560, 12304581943, 12360110234, 12414910405, 12468981368, 12522321969, 12574930985, 12626807120,
  12677949000, 12728355166, 12778024066, 12826954051, 12875143357, 12922590104, 12969292274, 13015247699, 13060454034, 13104908724,
  13148613892, 13191571707, 13233784216, 13275253305, 13315980907, 13355968918, 13395219917, 13433735123, 13471516362, 13508565423,
  13544884058, 13580473982, 13615336872, 13649474368, 13682888073, 13715579507, 13747550198, 13778801636, 13809335273, 13839152524,
  13868254766, 13896643290, 13924319396, 13951284348, 13977539369, 14003085645, 14027924273, 14052056361, 14075482978, 14098205154,
  14120223879, 14141540104, 14162154740, 14182068656, 14201282630, 14219797451, 14237613867, 14254732587, 14271154276, 14286879557,
  14301909688, 14316246441, 14329890182, 14342841347, 14355100211, 14366667007, 14377542040, 14387725451, 14397217335, 14406018472,
  14414128858, 14421548441, 14428277121, 14434314750, 14439661130, 14444316014, 14448279234, 14451550440, 14454129229, 14456015144,
  14457207812, 14457706670, 14457511094, 14456620549, 14455034298, 14452751987, 14449772904, 14446096125, 14441720667, 14436645479,
  14430869447, 14424391550, 14417210539, 14409325093, 14400733821, 14391435262, 14381428049, 14370710566, 14359281117, 14347137927,
  14334279399, 14320703728, 14306408618, 14291392101, 14275652023, 14259185959, 14241991705, 14224066607, 14205408306, 14186013889,
  14165880628, 14145005593, 14123385720, 14101017844, 14077898637, 14054024602, 14029392122, 14003997429, 13977836592, 13950905529,
  13923199941, 13894715532, 13865447613, 13835391285, 13804541429, 13772892690, 13740439463, 13707175878, 13673095775, 13638192691,
  13602459837, 13565890154, 13528476086, 13490209658, 13451082442, 13411085511, 13370209383, 13328443970, 13285778503, 13242201486,
  13197700500, 13152262138, 13105871850, 13058513740, 13010170321, 12960822152, 12910447388, 12859021120, 12806513651, 12753530533,
  12700079688, 12646147739, 12591715701, 12536791515, 12481372299, 12425548751, 12369146569, 12312246040, 12254844150, 12196937849,
  12138524041, 12079599586, 12020161305, 11960205970, 11899724406, 11838719200, 11777186986, 11715124345, 11652527810, 11589393861,
  11525712737, 11461487010, 11396712999, 11331386977, 11265505138, 11199057158, 11132045598, 11064466492, 10996315786, 10927589371,
  10858283072, 10788392644, 10717913774, 10646835146, 10575159233, 10502881496, 10429997318, 10356501999, 10282390756, 10207746495,
  10132637596, 10056882720, 9980491478, 9903443593, 9825733564, 9747371178, 9668335346, 9588620276, 9508315084, 9427318578,
  9345624576, 9263226804, 9180118824, 9096294079, 9011745892, 8926484562, 8840485925, 8753742860, 8666248050, 8578012052,
  8489009185, 8399231658, 8308690179, 8217357812, 8125283749, 8032421131, 7938741701, 7844236456, 7748896117, 7652711187,
  7555692778, 7457809978, 7359052506, 7259409819, 7158871040, 7057447478, 6955105120, 6851832109, 6747616258, 6642479307,
  6536392107, 6429289274, 6321211359, 6212131887, 6102013744, 5990882788, 5878678861, 5765437386, 5651083968, 5535639807,
  5419076113, 5301372062, 5182511745, 5062470887, 4941224012, 4818752223, 4695031885, 4570038497, 4443748337, 4316129093,
  4187176728, 4056835913, 3925074818, 3791859885, 3657155379, 3520923107, 3383123288, 3243712368, 3102644919, 2959871606,
  2815350980, 2669011179, 2520790402, 2370621623, 2218431320, 2064138803, 1907655645, 1748883287, 1587716168, 1424023193,
  1257663397, 1088474678, 916267450, 740819193, 561858244, 379052828, 191982477, 0]

private def c172_m0 : List Nat :=
[0, 119471368, 238355333, 356651798, 474360654, 591481784, 708015059, 823960341, 939317480, 1054086315,
  1168266672, 1281858366, 1394861199, 1507274961, 1619099427, 1730334360, 1840979509, 1951034608, 2060499376, 2169373517,
  2277656719, 2385348654, 2492448977, 2598957325, 2704873318, 2810196556, 2914926621, 3019063074, 3122605456, 3225553288,
  3327906067, 3429663267, 3530824338, 3631388705, 3731355766, 3830724893, 3929495428, 4027666685, 4125237945, 4222208457,
  4318577435, 4414344057, 4509507462, 4604066749, 4698020973, 4791369142, 4884110217, 4976243105, 5067766655, 5158679655,
  5248980826, 5338668814, 5427742182, 5516199400, 5604038833, 5691258715, 5777860414, 5863845279, 5949214642, 6033969817,
  6118112458, 6201644367, 6284566788, 6366880946, 6448588024, 6529689213, 6610185685, 6690078596, 6769369082, 6848058237,
  6926147163, 7003636943, 7080528644, 7156823314, 7232521957, 7307625533, 7382135037, 7456051499, 7529375825, 7602108874,
  7674251597, 7745804899, 7816769695, 7887147021, 7956937699, 8026142504, 8094762221, 8162797674, 8230249611, 8297118762,
  8363405838, 8429111532, 8494236517, 8558781478, 8622747082, 8686133945, 8748942665, 8811173852, 8872828096, 8933906031,
  8994408208, 9054335064, 9113687082, 9172464723, 9230668974, 9288299803, 9345357643, 9401842910, 9457755997, 9513097278,
  9567867107, 9622065817, 9675693719, 9728751071, 9781238143, 9833155185, 9884502425, 9935280069, 9985488302, 10035127251,
  10084197057, 10132697839, 10180629693, 10227992694, 10274786854, 10321012202, 10366668743, 10411756458, 10456275304, 10500225215,
  10543606100, 10586417843, 10628660264, 10670333198, 10711436453, 10751969814, 10791933038, 10831325856, 10870148482, 10908401527,
  10946084545, 10983197146, 11019738827, 11055709054, 11091107354, 11125933133, 11160185768, 11193865157, 11226970610, 11259501406,
  11291456791, 11322835978, 11353638147, 11383862442, 11413508074, 11442574117, 11471059609, 11498963552, 11526285013, 11553022917,
  11579176149, 11604743663, 11629724262, 11654117042, 11677920833, 11701134306, 11723756087, 11745784757, 11767218850, 11788056973,
  11808297561, 11827938998, 11846979616, 11865417694, 11883251586, 11900479458, 11917099418, 11933109514, 11948507931, 11963292696,
  11977461466, 11991012148, 12003942507, 12016250105, 12027932668, 12038987587, 12049412472, 12059204515, 12068361047, 12076879247,
  12084756191, 12091988877, 12098574179, 12104508843, 12109789522, 12114412752, 12118374946, 12121672399, 12124301240, 12126257597,
  12127537297, 12128136008, 12128049227, 12127272268, 12125800251, 12123628092, 12120750482, 12117161880, 12112856488, 12107828301,
  12102070930, 12095577663, 12088341436, 12080354797, 12071609869, 12062098302, 12051811222, 12040739190, 12028872056, 12016198907,
  12002707947, 11988386339, 11973220019, 11957193413, 11940289088, 11922487226, 11903763986, 11884656382, 11865162708, 11845281233,
  11825010217, 11804409499, 11783506325, 11762206274, 11740507543, 11718404043, 11695898199, 11672988152, 11649672022, 11625947908,
  11601809503, 11577259258, 11552295212, 11526915384, 11501117772, 11474895830, 11448242929, 11421166111, 11393672503, 11365741494,
  11337366225, 11308563243, 11279325657, 11249656006, 11219575979, 11189049801, 11158070328, 11126640052, 11094766400, 11062437167,
  11029649923, 10996402200, 10962691520, 10928515363, 10893876284, 10858771733, 10823193957, 10787140300, 10750613350, 10713610419,
  10676139426, 10638186990, 10599734123, 10560788765, 10521348031, 10481502615, 10441078213, 10400155108, 10358730285, 10316800689,
  10274363221, 10231414740, 10187952061, 10143971955, 10099465243, 10054434510, 10008876384, 9962787444, 9916164220, 9869003188,
  9821294582, 9773040972, 9724238672, 9674883953, 9624973002, 9574495494, 9523453984, 9471844503, 9419662991, 9366905336,
  9313567359, 9259644811, 9205133372, 9150021723, 9094312332, 9038000656, 8981082071, 8923551872, 8865405272, 8806725172,
  8747579945, 8687788247, 8627359684, 8566273971, 8504525602, 8442124359, 8379049146, 8315294164, 8250948523, 8185911024,
  8120175479, 8053735605, 7986584957, 7918716972, 7850124965, 7780819225, 7710775582, 7639986906, 7568445871, 7496163024,
  7423112676, 7349287027, 7274696776, 7199314975, 7123190806, 7046277400, 6968546490, 6889989059, 6810595819, 6730357260,
  6649284480, 6567346555, 6484533190, 6400833830, 6316237581, 6230755739, 6144354274, 6057021314, 5968744653, 5879546016,
  5789396234, 5698229906, 5606087560, 5512942703, 5418758198, 5323559882, 5227287571, 5129976664, 5031552739, 4932036970,
  4831400536, 4729622584, 4626687171, 4522569990, 4417245528, 4310694849, 4202894278, 4093819273, 3983446062, 3871742285,
  3758703853, 3644275379, 3528424972, 3411119008, 3292321681, 3171994719, 3050098256, 2926588645, 2801420358, 2674543944,
  2545917830, 2415470012, 2283138534, 2148856188, 2012549248, 1874136788, 1733530107, 1590630318, 1445331471, 1297501993,
  1147000322, 993663589, 837301184, 677689155, 514553692, 347559435, 176278756, 0]

private def c172_out : List Nat :=
[0, 119471316, 238355230, 356651644, 474360450, 591481530, 708014755, 823959987, 939317077, 1054085863,
  1168266172, 1281857818, 1394860604, 1507274319, 1619098738, 1730333625, 1840978728, 1951033782, 2060498505, 2169372601,
  2277655759, 2385347651, 2492447931, 2598956236, 2704872186, 2810195382, 2914925405, 3019061817, 3122604159, 3225551951,
  3327904690, 3429661850, 3530822882, 3631387210, 3731354233, 3830723322, 3929493820, 4027665040, 4125236263, 4222206739,
  4318575681, 4414342268, 4509505638, 4604064890, 4698019080, 4791367216, 4884108258, 4976241113, 5067764631, 5158677600,
  5248978740, 5338666697, 5427740034, 5516197222, 5604036625, 5691256478, 5777858148, 5863842985, 5949212320, 6033967467,
  6118110080, 6201641962, 6284564356, 6366878488, 6448585541, 6529686705, 6610183153, 6690076039, 6769366501, 6848055632,
  6926144534, 7003634291, 7080525970, 7156820618, 7232519239, 7307622793, 7382132276, 7456048717, 7529373022, 7602106051,
  7674248754, 7745802037, 7816766815, 7887144123, 7956934783, 8026139570, 8094759270, 8162794706, 8230246627, 8297115762,
  8363402822, 8429108500, 8494233470, 8558778416, 8622744005, 8686130853, 8748939559, 8811170732, 8872824963, 8933902885,
  8994405049, 9054331893, 9113683899, 9172461528, 9230665768, 9288296585, 9345354414, 9401839670, 9457752747, 9513094018,
  9567863837, 9622062537, 9675690430, 9728747773, 9781234837, 9833151871, 9884499103, 9935276739, 9985484964, 10035123906,
  10084193705, 10132694480, 10180626328, 10227989323, 10274783478, 10321008821, 10366665357, 10411753067, 10456271909, 10500221816,
  10543602697, 10586414437, 10628656855, 10670329785, 10711433038, 10751966396, 10791929617, 10831322433, 10870145057, 10908398101,
  10946081117, 10983193717, 11019735397, 11055705623, 11091103922, 11125929701, 11160182336, 11193861725, 11226967179, 11259497976,
  11291453362, 11322832551, 11353634721, 11383859018, 11413504652, 11442570698, 11471056193, 11498960138, 11526281602, 11553019509,
  11579172744, 11604740262, 11629720865, 11654113650, 11677917445, 11701130922, 11723752708, 11745781384, 11767215483, 11788053612,
  11808294205, 11827935648, 11846976272, 11865414356, 11883248255, 11900476134, 11917096101, 11933106204, 11948504629, 11963289402,
  11977458180, 11991008870, 12003939237, 12016246843, 12027929415, 12038984342, 12049409236, 12059201288, 12068357829, 12076876039,
  12084752992, 12091985688, 12098571001, 12104505675, 12109786365, 12114409606, 12118371811, 12121669275, 12124298127, 12126254495,
  12127534207, 12128132930, 12128046161, 12127269214, 12125797209, 12123625062, 12120747465, 12117158875, 12112853496, 12107825322,
  12102067964, 12095574710, 12088338496, 12080351871, 12071606957, 12062095405, 12051808340, 12040736322, 12028869203, 12016196069,
  12002705124, 11988383531, 11973217226, 11957190635, 11940286325, 11922484479, 11903761255, 11884653667, 11865160009, 11845278550,
  11825007550, 11804406848, 11783503690, 11762203655, 11740504940, 11718401456, 11695895628, 11672985597, 11649669483, 11625945385,
  11601806996, 11577256767, 11552292737, 11526912925, 11501115329, 11474893403, 11448240518, 11421163716, 11393670124, 11365739131,
  11337363878, 11308560912, 11279323342, 11249653707, 11219573696, 11189047534, 11158068077, 11126637817, 11094764181, 11062434964,
  11029647736, 10996400029, 10962689365, 10928513224, 10893874161, 10858769626, 10823191866, 10787138225, 10750611291, 10713608375,
  10676137398, 10638184977, 10599732126, 10560786783, 10521346065, 10481500665, 10441076279, 10400153190, 10358728383, 10316798803,
  10274361351, 10231412886, 10187950223, 10143970133, 10099463437, 10054432720, 10008874610, 9962785686, 9916162478, 9869001462,
  9821292872, 9773039278, 9724236994, 9674882291, 9624971356, 9574493864, 9523452370, 9471842905, 9419661409, 9366903770,
  9313565809, 9259643277, 9205131854, 9150020221, 9094310846, 9037999186, 8981080617, 8923550434, 8865403850, 8806723766,
  8747578555, 8687786873, 8627358326, 8566272629, 8504524276, 8442123049, 8379047852, 8315292886, 8250947261, 8185909778,
  8120174249, 8053734391, 7986583759, 7918715790, 7850123799, 7780818075, 7710774448, 7639985787, 7568444768, 7496161937,
  7423111605, 7349285972, 7274695737, 7199313952, 7123189799, 7046276409, 6968545515, 6889988100, 6810594875, 6730356332,
  6649283568, 6567345659, 6484532310, 6400832966, 6316236733, 6230754907, 6144353458, 6057020514, 5968743869, 5879545248,
  5789395482, 5698229170, 5606086840, 5512941999, 5418757510, 5323559210, 5227286915, 5129976024, 5031552115, 4932036362,
  4831399944, 4729622008, 4626686611, 4522569446, 4417245000, 4310694337, 4202893782, 4093818793, 3983445598, 3871741837,
  3758703421, 3644274963, 3528424572, 3411118624, 3292321313, 3171994367, 3050097920, 2926588325, 2801420054, 2674543656,
  2545917558, 2415469756, 2283138294, 2148855964, 2012549040, 1874136596, 1733529931, 1590630158, 1445331327, 1297501865,
  1147000210, 993663493, 837301104, 677689091, 514553644, 347559403, 176278740, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 397 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 267 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 74679132 75258040 1000000 tailC_130_1024 267 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 156376139686 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    156376139686 * 578908 ^ 40 ≤ 50 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 50 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 397, (runPrimalTours 397 130 1024 40 (gsInitList180 397)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 397) (b := 130) (epsP := 1024) (s_sub_b := 267) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 74679132) (bp := 75258040) (p := 578908) (q := 1000000)
    (D := 1000000000) (A := 156376139686) (B := 50) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 397 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 225) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 397 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 225) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 397 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 397 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 397 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 397 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 397 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 397 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 397 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 397 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 119471315 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 397 W14_D_FIN W14_EPS_172 (runCone 397 w14OuterCone c172_out) = 119471315 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 119471315 D24 (35181580 * 35181580) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 397 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 397 397 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 397 397 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 397, (gsSchedUQ24_180 397 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 397 w14OuterStages = (runPrimalTours 397 172 W14_EPS_172 18 (runPrimalTours 397 130 W14_EPS_PRE 40 (gsInitList180 397))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 397 w14OuterStages = (runPrimalTours 397 172 44000 18 (runPrimalTours 397 130 1024 40 (gsInitList180 397))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 397 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 397) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 397) (le_refl 397)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 397) (le_refl 397)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 119471315 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 397 W14_D_FIN W14_EPS_172
            (runCone 397 w14OuterCone (gsSchedUQ24_180 397 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 397 W14_D_FIN W14_EPS_172 (runCone 397 w14OuterCone c172_out) := hmono_n
      _ = 119471315 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((119471315 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((35181580 * 35181580 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
