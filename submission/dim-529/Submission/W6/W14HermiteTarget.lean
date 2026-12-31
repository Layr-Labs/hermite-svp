import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 529` Hermite Multiplier (`gamma = 1105421 / 10000 = 110.542100`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x6 -> 171x2 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `157886881` (`gamma_exact = 110.542021 <= 110.542100`).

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
def W14_GAMMA_NUM : Nat := 1105421
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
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
[0, 1333668864, 2662285952, 3985851264, 5304364800, 6617826560, 7926236544, 9229594752, 10527901184, 11821155840,
  13109358720, 14392509824, 15670609152, 16943656704, 18211652480, 19474596480, 20732488704, 21985329152, 23233117824, 24475854720,
  25713539840, 26946173184, 28173754752, 29396284544, 30613762560, 31826188800, 33033563264, 34235885952, 35433156864, 36625376000,
  37812543360, 38994658944, 40171722752, 41343734784, 42510695040, 43672603520, 44829460224, 45981265152, 47128018304, 48269719680,
  49406369280, 50537967104, 51664513152, 52786007424, 53902449920, 55013840640, 56120179584, 57221466752, 58317702144, 59408885760,
  60495017600, 61576097664, 62652125952, 63723102464, 64789027200, 65849900160, 66905721344, 67956490752, 69002208384, 70042874240,
  71078488320, 72109050624, 73134561152, 74155019904, 75170426880, 76180782080, 77186085504, 78186337152, 79181537024, 80171685120,
  81156781440, 82136825984, 83111818752, 84081759744, 85046648960, 86006486400, 86961272064, 87911005952, 88855688064, 89795318400,
  90729896960, 91659423744, 92583898752, 93503321984, 94417693440, 95327013120, 96231281024, 97130497152, 98024661504, 98913774080,
  99797834880, 100676843904, 101550801152, 102419706624, 103283560320, 104142362240, 104996112384, 105844810752, 106688457344, 107527052160,
  108360595200, 109189086464, 110012525952, 110830913664, 111644249600, 112452533760, 113255766144, 114053946752, 114847075584, 115635152640,
  116418177920, 117196151424, 117969073152, 118736943104, 119499761280, 120257527680, 121010242304, 121757905152, 122500516224, 123238075520,
  123970583040, 124698038784, 125420442752, 126137794944, 126850095360, 127557344000, 128259540864, 128956685952, 129648779264, 130335820800,
  131017810560, 131694748544, 132366634752, 133033469184, 133695251840, 134351982720, 135003661824, 135650289152, 136291864704, 136928388480,
  137559860480, 138186280704, 138807649152, 139423965824, 140035230720, 140641443840, 141242605184, 141838714752, 142429772544, 143015778560,
  143596732800, 144172635264, 144743485952, 145309284864, 145870032000, 146425727360, 146976370944, 147521962752, 148062502784, 148597991040,
  149128427520, 149653812224, 150174145152, 150689426304, 151199655680, 151704833280, 152204959104, 152700033152, 153190055424, 153675025920,
  154154944640, 154629811584, 155099626752, 155564390144, 156024101760, 156478761600, 156928369664, 157372925952, 157812430464, 158246883200,
  158676284160, 159100633344, 159519930752, 159934176384, 160343370240, 160747512320, 161146602624, 161540641152, 161929627904, 162313562880,
  162692446080, 163066277504, 163435057152, 163798785024, 164157461120, 164511085440, 164859657984, 165203178752, 165541647744, 165875064960,
  166203430400, 166526744064, 166845005952, 167158216064, 167466374400, 167769480960, 168067535744, 168360538752, 168648489984, 168931389440,
  169209237120, 169482033024, 169749777152, 170012469504, 170270110080, 170522698880, 170770235904, 171012721152, 171250154624, 171482536320,
  171709866240, 171932144384, 172149370752, 172361545344, 172568668160, 172770739200, 172967758464, 173159725952, 173346641664, 173528505600,
  173705317760, 173877078144, 174043786752, 174205443584, 174362048640, 174513601920, 174660103424, 174801553152, 174937951104, 175069297280,
  175195591680, 175316834304, 175433025152, 175544164224, 175650251520, 175751287040, 175847270784, 175938202752, 176024082944, 176104911360,
  176180688000, 176251412864, 176317085952, 176377707264, 176433276800, 176483794560, 176529260544, 176569674752, 176605037184, 176635347840,
  176660606720, 176680813824, 176695969152, 176706072704, 176711124480, 176711124480, 176706072704, 176695969152, 176680813824, 176660606720,
  176635347840, 176605037184, 176569674752, 176529260544, 176483794560, 176433276800, 176377707264, 176317085952, 176251412864, 176180688000,
  176104911360, 176024082944, 175938202752, 175847270784, 175751287040, 175650251520, 175544164224, 175433025152, 175316834304, 175195591680,
  175069297280, 174937951104, 174801553152, 174660103424, 174513601920, 174362048640, 174205443584, 174043786752, 173877078144, 173705317760,
  173528505600, 173346641664, 173159725952, 172967758464, 172770739200, 172568668160, 172361545344, 172149370752, 171932144384, 171709866240,
  171482536320, 171250154624, 171012721152, 170770235904, 170522698880, 170270110080, 170012469504, 169749777152, 169482033024, 169209237120,
  168931389440, 168648489984, 168360538752, 168067535744, 167769480960, 167466374400, 167158216064, 166845005952, 166526744064, 166203430400,
  165875064960, 165541647744, 165203178752, 164859657984, 164511085440, 164157461120, 163798785024, 163435057152, 163066277504, 162692446080,
  162313562880, 161929627904, 161540641152, 161146602624, 160747512320, 160343370240, 159934176384, 159519930752, 159100633344, 158676284160,
  158246883200, 157812430464, 157372925952, 156928369664, 156478761600, 156024101760, 155564390144, 155099626752, 154629811584, 154154944640,
  153675025920, 153190055424, 152700033152, 152204959104, 151704833280, 151199655680, 150689426304, 150174145152, 149653812224, 149128427520,
  148597991040, 148062502784, 147521962752, 146976370944, 146425727360, 145870032000, 145309284864, 144743485952, 144172635264, 143596732800,
  143015778560, 142429772544, 141838714752, 141242605184, 140641443840, 140035230720, 139423965824, 138807649152, 138186280704, 137559860480,
  136928388480, 136291864704, 135650289152, 135003661824, 134351982720, 133695251840, 133033469184, 132366634752, 131694748544, 131017810560,
  130335820800, 129648779264, 128956685952, 128259540864, 127557344000, 126850095360, 126137794944, 125420442752, 124698038784, 123970583040,
  123238075520, 122500516224, 121757905152, 121010242304, 120257527680, 119499761280, 118736943104, 117969073152, 117196151424, 116418177920,
  115635152640, 114847075584, 114053946752, 113255766144, 112452533760, 111644249600, 110830913664, 110012525952, 109189086464, 108360595200,
  107527052160, 106688457344, 105844810752, 104996112384, 104142362240, 103283560320, 102419706624, 101550801152, 100676843904, 99797834880,
  98913774080, 98024661504, 97130497152, 96231281024, 95327013120, 94417693440, 93503321984, 92583898752, 91659423744, 90729896960,
  89795318400, 88855688064, 87911005952, 86961272064, 86006486400, 85046648960, 84081759744, 83111818752, 82136825984, 81156781440,
  80171685120, 79181537024, 78186337152, 77186085504, 76180782080, 75170426880, 74155019904, 73134561152, 72109050624, 71078488320,
  70042874240, 69002208384, 67956490752, 66905721344, 65849900160, 64789027200, 63723102464, 62652125952, 61576097664, 60495017600,
  59408885760, 58317702144, 57221466752, 56120179584, 55013840640, 53902449920, 52786007424, 51664513152, 50537967104, 49406369280,
  48269719680, 47128018304, 45981265152, 44829460224, 43672603520, 42510695040, 41343734784, 40171722752, 38994658944, 37812543360,
  36625376000, 35433156864, 34235885952, 33033563264, 31826188800, 30613762560, 29396284544, 28173754752, 26946173184, 25713539840,
  24475854720, 23233117824, 21985329152, 20732488704, 19474596480, 18211652480, 16943656704, 15670609152, 14392509824, 13109358720,
  11821155840, 10527901184, 9229594752, 7926236544, 6617826560, 5304364800, 3985851264, 2662285952, 1333668864, 0]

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
[0, 191029779, 381340272, 570931479, 759803400, 947956034, 1135389379, 1322103432, 1508098188, 1693373642,
  1877929787, 2061766613, 2244884111, 2427282269, 2608961072, 2789920506, 2970160555, 3149681200, 3328482424, 3506564206,
  3683926527, 3860569365, 4036492700, 4211696509, 4386180770, 4559945461, 4732990559, 4905316042, 5076921887, 5247808072,
  5417974576, 5587421376, 5756148452, 5924155783, 6091443349, 6258011131, 6423859110, 6588987268, 6753395589, 6917084056,
  7080052654, 7242301370, 7403830190, 7564639103, 7724728097, 7884097163, 8042746293, 8200675480, 8357884719, 8514374004,
  8670143333, 8825192704, 8979522117, 9133131573, 9286021074, 9438190625, 9589640231, 9740369899, 9890379638, 10039669458,
  10188239371, 10336089390, 10483219529, 10629629805, 10775320235, 10920290839, 11064541636, 11208072649, 11350883901, 11492975417,
  11634347222, 11774999344, 11914931811, 12054144652, 12192637898, 12330411580, 12467465731, 12603800385, 12739415576, 12874311339,
  13008487710, 13141944727, 13274682426, 13406700846, 13538000026, 13668580004, 13798440820, 13927582513, 14056005124, 14183708692,
  14310693257, 14436958859, 14562505538, 14687333332, 14811442281, 14934832423, 15057503797, 15179456439, 15300690385, 15421205671,
  15541002330, 15660080396, 15778439900, 15896080872, 16013003341, 16129207333, 16244692872, 16359459981, 16473508680, 16586838987,
  16699450917, 16811344482, 16922519691, 17032976550, 17142715062, 17251735226, 17360037037, 17467620485, 17574485558, 17680632238,
  17786060502, 17890770322, 17994761666, 18098034494, 18200588762, 18302424418, 18403541405, 18503939658, 18603619105, 18702579666,
  18800821252, 18898343767, 18995147104, 19091231148, 19186595772, 19281240838, 19375166198, 19468371691, 19560857142, 19652622362,
  19743667147, 19833991277, 19923594514, 20012476637, 20100637444, 20188076751, 20274794389, 20360790206, 20446064065, 20530615851,
  20614445457, 20697552794, 20779937784, 20861600366, 20942540491, 21022758124, 21102253243, 21181025838, 21259075911, 21336403475,
  21413008556, 21488891190, 21564051423, 21638489312, 21712204923, 21785198333, 21857469626, 21929018896, 21999846245, 22069951783,
  22139335627, 22207997903, 22275938742, 22343158282, 22409656668, 22475434050, 22540490585, 22604826433, 22668441760, 22731336736,
  22793511535, 22854966335, 22915701318, 22975716674, 23035012604, 23093589312, 23151447002, 23208585880, 23265006152, 23320708025,
  23375691704, 23429957394, 23483505305, 23536335645, 23588448620, 23639844433, 23690523286, 23740485376, 23789730897, 23838260041,
  23886072995, 23933169942, 23979551061, 24025216524, 24070166500, 24114401151, 24157920634, 24200725098, 24242814689, 24284189546,
  24324849800, 24364795574, 24404026981, 24442544126, 24480347103, 24517435998, 24553810885, 24589471826, 24624418873, 24658652067,
  24692171435, 24724976991, 24757068736, 24788446658, 24819110731, 24849060912, 24878297144, 24906819353, 24934627447, 24961721317,
  24988100836, 25013765858, 25038716217, 25062951728, 25086472183, 25109277353, 25131366986, 25152740807, 25173398516, 25193339787,
  25212564268, 25231071580, 25248861314, 25265933033, 25282286268, 25297920519, 25312835253, 25327029900, 25340503854, 25353256470,
  25365287064, 25376594908, 25387179232, 25397039218, 25406174001, 25414582665, 25422264238, 25429217691, 25435441936, 25440935819,
  25445698117, 25449727534, 25453022696, 25455582144, 25457404326, 25458487592, 25458830180, 25458430208, 25457285660, 25455394367,
  25452753984, 25449361956, 25445220406, 25440331502, 25434697293, 25428319664, 25421200548, 25413341841, 25404746122, 25395414610,
  25385349130, 25374551473, 25363023390, 25350766596, 25337782768, 25324073546, 25309640533, 25294485249, 25278609222, 25262013941,
  25244700860, 25226671393, 25207926917, 25188468722, 25168298110, 25147416343, 25125824646, 25103524204, 25080516114, 25056801484,
  25032381383, 25007256841, 24981428848, 24954898355, 24927666273, 24899733471, 24871100727, 24841768830, 24811738528, 24781010530,
  24749585500, 24717464063, 24684647476, 24651137512, 24616934535, 24582038981, 24546451127, 24510171205, 24473199520, 24435536213,
  24397181379, 24358135798, 24318399466, 24277972331, 24236854293, 24195045204, 24152544866, 24109353031, 24065469533, 24020894021,
  23975626092, 23929665289, 23883011240, 23835663379, 23787621085, 23738883822, 23689450853, 23639321824, 23588496023, 23536972527,
  23484750351, 23431828445, 23378205695, 23323881080, 23268853351, 23213121187, 23156683198, 23099537921, 23041683990, 22983119789,
  22923843622, 22863853713, 22803148468, 22741726079, 22679584250, 22616721015, 22553134219, 22488821438, 22423780466, 22358008650,
  22291503631, 22224262496, 22156282517, 22087560765, 22018094174, 21947879580, 21876913655, 21805192902, 21732713705, 21659472294,
  21585464739, 21510686958, 21435134653, 21358803526, 21281688889, 21203785842, 21125089268, 21045593812, 20965293867, 20884183564,
  20802256743, 20719506942, 20635927370, 20551510969, 20466250183, 20380137037, 20293163104, 20205319455, 20116596609, 20026984478,
  19936472294, 19845048559, 19752700855, 19659415775, 19565178769, 19469973941, 19373783804, 19276588917, 19178367436, 19079094450,
  18978740262, 18877910426, 18776612864, 18674834197, 18572555441, 18469784537, 18366518604, 18262848338, 18158599438, 18053852191,
  17948603584, 17842850565, 17736590038, 17629818866, 17522533866, 17414731813, 17306403531, 17197551608, 17088172676, 16978263317,
  16867820064, 16756839398, 16645311556, 16533239111, 16420618382, 16307445643, 16193717086, 16079422388, 15964564110, 15849138286,
  15733140862, 15616567729, 15499414712, 15381677567, 15263351978, 15144426632, 15024904001, 14904779547, 14784048651, 14662706613,
  14540748652, 14418257674, 14295302057, 14171700463, 14047462504, 13922567901, 13797011154, 13670802049, 13543919499, 13416357711,
  13288205801, 13159362577, 13029821858, 12899577368, 12768622669, 12636951206, 12504556302, 12371448254, 12237602899, 12103013116,
  11967671589, 11831588873, 11694739287, 11557115042, 11418726846, 11279547761, 11139626980, 10998917644, 10857391497, 10715039534,
  10571852477, 10427820830, 10282955703, 10137226185, 9990621994, 9843132590, 9694747092, 9545476812, 9395287736, 9244168007,
  9092105437, 8939121768, 8785187850, 8630238300, 8474313666, 8317387476, 8159422615, 8000444942, 7840394297, 7679306104,
  7517105968, 7353815090, 7189404678, 7023853909, 6857146873, 6689259297, 6520165704, 6349847197, 6178280141, 6005440036,
  5831303158, 5655837196, 5479038114, 5300850581, 5121242768, 4940181117, 4757629894, 4573550904, 4387904367, 4200646728,
  4011732562, 3821112530, 3628745186, 3434558666, 3238491172, 3040475675, 2840438653, 2638299417, 2433969542, 2227350466,
  2018336629, 1806796936, 1592590422, 1375554985, 1155501039, 932206063, 705398397, 474746263, 239829194, 0]

private def eVec130 : List Nat :=
[0, 8655499, 17283521, 25883830, 34456190, 43000370, 51516137, 60003262, 68461518, 76890677,
  85290516, 93660812, 102001344, 110311893, 118592242, 126842174, 135061475, 143249934, 151407340, 159533485,
  167628161, 175691164, 183722290, 191721338, 199688108, 207622404, 215524028, 223392788, 231228491, 239030947,
  246799967, 254535365, 262236957, 269904560, 277537992, 285137077, 292701635, 300231493, 307726477, 315186416,
  322611141, 330000485, 337354281, 344672367, 351954580, 359200762, 366410754, 373584401, 380721549, 387822046,
  394885741, 401912487, 408902138, 415854548, 422769577, 429647083, 436486928, 443288976, 450053091, 456779142,
  463466996, 470116525, 476727603, 483300103, 489833903, 496328881, 502784918, 509201896, 515579700, 521918215,
  528217329, 534476933, 540696918, 546877177, 553017607, 559118103, 565178566, 571198897, 577178997, 583118772,
  589018127, 594876972, 600695215, 606472769, 612209548, 617905466, 623560440, 629174390, 634747236, 640278900,
  645769306, 651218380, 656626051, 661992245, 667316896, 672599936, 677841298, 683040918, 688198736, 693314689,
  698388719, 703420768, 708410781, 713358704, 718264485, 723128071, 727949415, 732728469, 737465186, 742159523,
  746811435, 751420883, 755987826, 760512225, 764994045, 769433251, 773829807, 778183683, 782494847, 786763271,
  790988927, 795171789, 799311831, 803409031, 807463366, 811474817, 815443363, 819368989, 823251677, 827091412,
  830888182, 834641974, 838352777, 842020582, 845645381, 849227168, 852765937, 856261683, 859714405, 863124101,
  866490771, 869814415, 873095037, 876332640, 879527234, 882678826, 885787430, 888853060, 891875733, 894855468,
  897792287, 900686212, 903537271, 906345490, 909110900, 911833533, 914513424, 917150607, 919745122, 922297008,
  924806308, 927273065, 929697325, 932079136, 934418546, 936715607, 938970372, 941182895, 943353232, 945481441,
  947567582, 949611715, 951613902, 953574209, 955492700, 957369442, 959204504, 960997956, 962749869, 964460316,
  966129369, 967757106, 969343602, 970888935, 972393185, 973856431, 975278755, 976660240, 978000969, 979301028,
  980560502, 981779479, 982958047, 984096295, 985194313, 986252192, 987270026, 988247906, 989185927, 990084185,
  990942774, 991761792, 992541337, 993281506, 993982400, 994644118, 995266761, 995850432, 996395231, 996901264,
  997368632, 997797442, 998187798, 998539805, 998853572, 999129204, 999366810, 999566498, 999728377, 999852556,
  999939146, 999988257, 1000000000, 999974487, 999911831, 999812143, 999675537, 999502127, 999292026, 999045349,
  998762210, 998442726, 998087010, 997695181, 997267353, 996803643, 996304169, 995769047, 995198396, 994592334,
  993950978, 993274447, 992562860, 991816336, 991034994, 990218954, 989368336, 988483258, 987563843, 986610209,
  985622478, 984600769, 983545205, 982455905, 981332992, 980176585, 978986808, 977763780, 976507625, 975218463,
  973896416, 972541606, 971154156, 969734187, 968281821, 966797180, 965280387, 963731563, 962150831, 960538314,
  958894132, 957218409, 955511388, 953773308, 952004409, 950204928, 948375099, 946515158, 944625335, 942705859,
  940756960, 938778864, 936771794, 934735975, 932671626, 930578969, 928458219, 926309594, 924133308, 921929573,
  919698601, 917440602, 915155782, 912844349, 910506508, 908142461, 905752409, 903336554, 900895093, 898428223,
  895936141, 893419039, 890877110, 888310546, 885719536, 883104267, 880464927, 877801700, 875114771, 872404321,
  869670532, 866913583, 864133652, 861330917, 858505551, 855657731, 852787627, 849895413, 846981257, 844045328,
  841087795, 838108823, 835108577, 832087220, 829044916, 825981825, 822898108, 819793922, 816669426, 813524775,
  810360125, 807175629, 803971440, 800747710, 797504588, 794242225, 790960768, 787660364, 784341158, 781003296,
  777646920, 774272174, 770879199, 767468134, 764039119, 760592292, 757127790, 753645749, 750146304, 746629589,
  743095736, 739544878, 735977145, 732392667, 728791573, 725173991, 721540047, 717889867, 714223577, 710541300,
  706843159, 703129277, 699399773, 695654769, 691894384, 688118736, 684327942, 680522119, 676701383, 672865848,
  669015628, 665150836, 661271584, 657377984, 653470145, 649548177, 645612190, 641662290, 637698585, 633721181,
  629730184, 625725697, 621707825, 617676671, 613632336, 609574923, 605504532, 601421262, 597325213, 593216483,
  589095170, 584961370, 580815179, 576656694, 572486007, 568303214, 564108407, 559901678, 555683121, 551452824,
  547210880, 542968936, 538726992, 534485048, 530243104, 526001160, 521759216, 517517272, 513275328, 509033384,
  504791440, 500549496, 496307552, 492065608, 487823664, 483581720, 479339776, 475097832, 470855888, 466613944,
  462372000, 458130056, 453888112, 449646168, 445404224, 441162280, 436920335, 432678390, 428436445, 424194500,
  419952555, 415710610, 411468665, 407226720, 402984775, 398742830, 394500885, 390258940, 386016995, 381775050,
  377533105, 373291160, 369049215, 364807270, 360565325, 356323380, 352081435, 347839490, 343597545, 339355600,
  335113655, 330871710, 326629765, 322387820, 318145875, 313903930, 309661985, 305420040, 301178095, 296936150,
  292694205, 288452260, 284210315, 279968370, 275726425, 271484480, 267242535, 263000590, 258758645, 254516700,
  250274755, 246032810, 241790865, 237548920, 233306975, 229065030, 224823085, 220581140, 216339195, 212097250,
  207855305, 203613360, 199371415, 195129470, 190887525, 186645580, 182403635, 178161690, 173919745, 169677800,
  165435855, 161193910, 156951965, 152710020, 148468075, 144226130, 139984185, 135742240, 131500295, 127258350,
  123016405, 118774460, 114532515, 110290570, 106048625, 101806680, 97564735, 93322790, 89080845, 84838900,
  80596955, 76355010, 72113065, 67871120, 63629175, 59387230, 55145285, 50903340, 46661395, 42419450,
  38177505, 33935560, 29693615, 25451670, 21209725, 16967780, 12725835, 8483890, 4241945, 0]

private def u130 : List Nat :=
[0, 191029780, 381340273, 570931480, 759803401, 947956035, 1135389380, 1322103433, 1508098189, 1693373643,
  1877929788, 2061766614, 2244884112, 2427282270, 2608961073, 2789920508, 2970160557, 3149681202, 3328482426, 3506564208,
  3683926529, 3860569367, 4036492702, 4211696511, 4386180772, 4559945463, 4732990561, 4905316044, 5076921889, 5247808074,
  5417974578, 5587421379, 5756148455, 5924155786, 6091443352, 6258011134, 6423859113, 6588987271, 6753395592, 6917084059,
  7080052657, 7242301373, 7403830193, 7564639106, 7724728100, 7884097166, 8042746296, 8200675483, 8357884723, 8514374008,
  8670143337, 8825192708, 8979522121, 9133131577, 9286021078, 9438190629, 9589640235, 9740369903, 9890379642, 10039669462,
  10188239375, 10336089394, 10483219533, 10629629809, 10775320239, 10920290843, 11064541641, 11208072654, 11350883906, 11492975422,
  11634347227, 11774999349, 11914931816, 12054144657, 12192637903, 12330411585, 12467465736, 12603800390, 12739415581, 12874311344,
  13008487715, 13141944732, 13274682431, 13406700851, 13538000031, 13668580009, 13798440825, 13927582519, 14056005130, 14183708698,
  14310693263, 14436958865, 14562505544, 14687333338, 14811442287, 14934832429, 15057503803, 15179456445, 15300690391, 15421205677,
  15541002336, 15660080402, 15778439906, 15896080878, 16013003347, 16129207339, 16244692878, 16359459987, 16473508686, 16586838993,
  16699450923, 16811344489, 16922519698, 17032976557, 17142715069, 17251735233, 17360037044, 17467620492, 17574485565, 17680632245,
  17786060509, 17890770329, 17994761673, 18098034501, 18200588769, 18302424425, 18403541412, 18503939665, 18603619112, 18702579673,
  18800821259, 18898343774, 18995147111, 19091231155, 19186595779, 19281240845, 19375166205, 19468371698, 19560857149, 19652622369,
  19743667154, 19833991284, 19923594521, 20012476645, 20100637452, 20188076759, 20274794397, 20360790214, 20446064073, 20530615859,
  20614445465, 20697552802, 20779937792, 20861600374, 20942540499, 21022758132, 21102253251, 21181025846, 21259075919, 21336403483,
  21413008564, 21488891198, 21564051431, 21638489320, 21712204931, 21785198341, 21857469634, 21929018904, 21999846253, 22069951791,
  22139335635, 22207997911, 22275938750, 22343158290, 22409656676, 22475434058, 22540490593, 22604826441, 22668441768, 22731336744,
  22793511543, 22854966343, 22915701326, 22975716682, 23035012612, 23093589320, 23151447010, 23208585888, 23265006160, 23320708033,
  23375691712, 23429957402, 23483505313, 23536335653, 23588448628, 23639844441, 23690523294, 23740485384, 23789730905, 23838260049,
  23886073003, 23933169950, 23979551069, 24025216532, 24070166508, 24114401159, 24157920642, 24200725106, 24242814697, 24284189554,
  24324849808, 24364795582, 24404026989, 24442544134, 24480347111, 24517436006, 24553810893, 24589471834, 24624418881, 24658652075,
  24692171443, 24724976999, 24757068744, 24788446666, 24819110739, 24849060920, 24878297152, 24906819361, 24934627455, 24961721325,
  24988100844, 25013765866, 25038716225, 25062951736, 25086472191, 25109277361, 25131366994, 25152740815, 25173398524, 25193339795,
  25212564276, 25231071588, 25248861322, 25265933041, 25282286276, 25297920527, 25312835261, 25327029908, 25340503862, 25353256478,
  25365287072, 25376594916, 25387179240, 25397039226, 25406174009, 25414582673, 25422264246, 25429217699, 25435441944, 25440935827,
  25445698125, 25449727542, 25453022704, 25455582152, 25457404334, 25458487600, 25458830188, 25458430216, 25457285668, 25455394375,
  25452753992, 25449361964, 25445220414, 25440331510, 25434697301, 25428319672, 25421200556, 25413341849, 25404746130, 25395414618,
  25385349138, 25374551481, 25363023398, 25350766604, 25337782776, 25324073554, 25309640541, 25294485257, 25278609230, 25262013949,
  25244700868, 25226671401, 25207926925, 25188468730, 25168298118, 25147416351, 25125824654, 25103524212, 25080516122, 25056801492,
  25032381391, 25007256849, 24981428856, 24954898363, 24927666281, 24899733479, 24871100735, 24841768838, 24811738536, 24781010537,
  24749585507, 24717464070, 24684647483, 24651137519, 24616934542, 24582038988, 24546451134, 24510171212, 24473199527, 24435536220,
  24397181386, 24358135805, 24318399473, 24277972338, 24236854300, 24195045211, 24152544873, 24109353038, 24065469540, 24020894028,
  23975626099, 23929665296, 23883011247, 23835663386, 23787621092, 23738883829, 23689450860, 23639321831, 23588496030, 23536972534,
  23484750358, 23431828452, 23378205702, 23323881087, 23268853358, 23213121194, 23156683205, 23099537928, 23041683997, 22983119795,
  22923843628, 22863853719, 22803148474, 22741726085, 22679584256, 22616721021, 22553134225, 22488821444, 22423780472, 22358008656,
  22291503637, 22224262502, 22156282523, 22087560771, 22018094180, 21947879586, 21876913661, 21805192908, 21732713711, 21659472300,
  21585464745, 21510686964, 21435134659, 21358803532, 21281688895, 21203785848, 21125089274, 21045593818, 20965293873, 20884183570,
  20802256749, 20719506948, 20635927375, 20551510974, 20466250188, 20380137042, 20293163109, 20205319460, 20116596614, 20026984483,
  19936472299, 19845048564, 19752700860, 19659415780, 19565178774, 19469973946, 19373783809, 19276588922, 19178367441, 19079094455,
  18978740267, 18877910431, 18776612869, 18674834202, 18572555446, 18469784542, 18366518609, 18262848343, 18158599443, 18053852196,
  17948603589, 17842850570, 17736590042, 17629818870, 17522533870, 17414731817, 17306403535, 17197551612, 17088172680, 16978263321,
  16867820068, 16756839402, 16645311560, 16533239115, 16420618386, 16307445647, 16193717090, 16079422392, 15964564114, 15849138290,
  15733140866, 15616567733, 15499414716, 15381677571, 15263351982, 15144426636, 15024904005, 14904779551, 14784048655, 14662706617,
  14540748656, 14418257677, 14295302060, 14171700466, 14047462507, 13922567904, 13797011157, 13670802052, 13543919502, 13416357714,
  13288205804, 13159362580, 13029821861, 12899577371, 12768622672, 12636951209, 12504556305, 12371448257, 12237602902, 12103013119,
  11967671592, 11831588876, 11694739290, 11557115045, 11418726849, 11279547764, 11139626983, 10998917647, 10857391500, 10715039537,
  10571852480, 10427820832, 10282955705, 10137226187, 9990621996, 9843132592, 9694747094, 9545476814, 9395287738, 9244168009,
  9092105439, 8939121770, 8785187852, 8630238302, 8474313668, 8317387478, 8159422617, 8000444944, 7840394299, 7679306106,
  7517105970, 7353815092, 7189404680, 7023853911, 6857146875, 6689259299, 6520165706, 6349847199, 6178280143, 6005440038,
  5831303159, 5655837197, 5479038115, 5300850582, 5121242769, 4940181118, 4757629895, 4573550905, 4387904368, 4200646729,
  4011732563, 3821112531, 3628745187, 3434558667, 3238491173, 3040475676, 2840438654, 2638299418, 2433969543, 2227350467,
  2018336630, 1806796937, 1592590423, 1375554986, 1155501040, 932206064, 705398398, 474746264, 239829195, 0]

private def c170_out : List Nat :=
[0, 161202460, 321800321, 481793494, 641181887, 799965405, 958143948, 1115717413, 1272685694, 1429048678,
  1584806250, 1739958289, 1894504669, 2048445259, 2201779923, 2354508518, 2506630896, 2658146901, 2809056372, 2959359138,
  3109055023, 3258143840, 3406625394, 3554499500, 3701765982, 3848424676, 3994475430, 4139918102, 4284752559, 4428978676,
  4572596336, 4715605432, 4858005864, 4999797540, 5140980377, 5281554299, 5421519238, 5560875133, 5699621930, 5837759584,
  5975288054, 6112207308, 6248517319, 6384218069, 6519309544, 6653791736, 6787664645, 6920928275, 7053582639, 7185627754,
  7317063643, 7447890333, 7578107858, 7707716256, 7836715570, 7965105848, 8092887142, 8220059508, 8346623007, 8472577704,
  8597923669, 8722660974, 8846789695, 8970309913, 9093221713, 9215525182, 9337220410, 9458307490, 9578786519, 9698657599,
  9817920832, 9936576322, 10054624175, 10172064501, 10288897412, 10405123020, 10520741441, 10635752792, 10750157192, 10863954760,
  10977145618, 11089729888, 11201707693, 11313079158, 11423844408, 11534003569, 11643556766, 11752504127, 11860845778, 11968581845,
  12075712456, 12182237737, 12288157813, 12393472811, 12498182855, 12602288070, 12705788579, 12808684504, 12910975966, 13012663084,
  13113745977, 13214224760, 13314099549, 13413370459, 13512037609, 13610101115, 13707561091, 13804417648, 13900670893, 13996320930,
  14091367859, 14185811778, 14279652782, 14372890963, 14465526409, 14557559202, 14648989421, 14739817139, 14830042424, 14919665340,
  15008685944, 15097104290, 15184920424, 15272134387, 15358746215, 15444755936, 15530163573, 15614969142, 15699172654, 15782774113,
  15865773516, 15948170852, 16029966102, 16111159239, 16191750228, 16271739026, 16351125580, 16429909829, 16508091702, 16585671118,
  16662647987, 16739022209, 16814793673, 16889962258, 16964527832, 17038490252, 17111849362, 17184604994, 17256756968, 17328305091,
  17399249157, 17469588946, 17539324225, 17608454744, 17676980241, 17744900437, 17812215037, 17878923730, 17945026187, 18010522063,
  18075410994, 18139692597, 18203366469, 18266432188, 18328889311, 18390737373, 18451975888, 18512604344, 18572622206, 18632028913,
  18690823877, 18749006484, 18806576089, 18863532017, 18919873563, 18975599987, 19030710515, 19085204334, 19139080594, 19192338402,
  19244976822, 19296994870, 19348391513, 19399165663, 19449316175, 19498841840, 19547741381, 19596013444, 19643656592, 19690669292,
  19737049902, 19782796650, 19827910984, 19872394332, 19916248466, 19959475309, 20002076215, 20044052522, 20085405523, 20126136517,
  20166246786, 20205737592, 20244610179, 20282865747, 20320505503, 20357530635, 20393942313, 20429741688, 20464929865, 20499507905,
  20533476903, 20566837990, 20599592169, 20631740397, 20663283722, 20694223146, 20724559679, 20754294455, 20783428388, 20811962347,
  20839897209, 20867233890, 20893973228, 20920116044, 20945663137, 20970615289, 20994973261, 21018737825, 21041909734, 21064489691,
  21086478378, 21107876489, 21128684698, 21148903722, 21168534195, 21187576635, 21206031604, 21223899643, 21241181825, 21257878191,
  21273989252, 21289515501, 21304457408, 21318815423, 21332589975, 21345781471, 21358390297, 21370416783, 21381861272, 21392724085,
  21403005522, 21412705859, 21421825351, 21430364194, 21438322597, 21445700748, 21452498810, 21458716923, 21464355166, 21469413632,
  21473892391, 21477791488, 21481110944, 21483850755, 21486010892, 21487591300, 21488591859, 21489012464, 21488852983, 21488113259,
  21486793107, 21484892316, 21482411162, 21479350324, 21475709409, 21471488083, 21466685894, 21461302361, 21455337064, 21448789460,
  21441658976, 21433945566, 21425648589, 21416767372, 21407301208, 21397249357, 21386611045, 21375385463, 21363571866, 21351169373,
  21338177066, 21324593989, 21310419253, 21295651823, 21280290626, 21264334656, 21247782756, 21230634065, 21212887450, 21194541620,
  21175595238, 21156046920, 21135895235, 21115138824, 21093776155, 21071805645, 21049225658, 21026034503, 21002230566, 20977812042,
  20952777067, 20927123716, 20900850203, 20873954581, 20846434530, 20818287981, 20789512723, 20760106339, 20730066577, 20699390845,
  20668076776, 20636121576, 20603522595, 20570277027, 20536381962, 20501834411, 20466631260, 20430769265, 20394245088, 20357055271,
  20319196234, 20280664277, 20241455531, 20201566127, 20160991891, 20119728488, 20077771410, 20035115964, 19991757260, 19947690203,
  19902909471, 19857409505, 19811184487, 19764228391, 19716534801, 19668096975, 19618907815, 19568959831, 19518245101, 19466755229,
  19414481285, 19361413770, 19307542465, 19252856380, 19197343631, 19140991282, 19083785157, 19025709552, 18966746883, 18906877153,
  18846076298, 18784887642, 18723309445, 18661401546, 18599191191, 18536583959, 18473578047, 18410167366, 18346354341, 18282137113,
  18217513802, 18152482507, 18087036921, 18021179495, 17954908268, 17888221259, 17821116466, 17753587343, 17685627261, 17617243262,
  17548442473, 17479204283, 17409521833, 17339411670, 17268866903, 17197890071, 17126502863, 17054669504, 16982382850, 16909645393,
  16836464560, 16762828146, 16688733721, 16614178817, 16539160956, 16463677618, 16387731358, 16311319626, 16234434669, 16157073831,
  16079239700, 16000929588, 15922151414, 15842891797, 15763131749, 15682879210, 15602131295, 15520978698, 15439247115, 15357016829,
  15274284825, 15191048048, 15107303399, 15023047737, 14938277877, 14852990590, 14767176697, 14680838783, 14593973476, 14506577355,
  14418646950, 14330178737, 14241162950, 14151602159, 14061492678, 13970830778, 13879612646, 13787827957, 13695479266, 13602562604,
  13509073911, 13415009075, 13320363917, 13225134188, 13129315568, 13032896738, 12935880166, 12838261309, 12740035543, 12641198163,
  12541744382, 12441757101, 12341304693, 12240205814, 12138470070, 12036077176, 11933021626, 11829313202, 11724930808, 11619868645,
  11514215823, 11407871143, 11300828417, 11193081362, 11084623533, 10975448367, 10865549179, 10754936258, 10643585434, 10531489576,
  10418641360, 10305051332, 10190693803, 10075560973, 9959663541, 9842974559, 9725543209, 9607322622, 9488284531, 9368419919,
  9247719498, 9126173758, 9003793797, 8880548691, 8756428145, 8631421604, 8505518174, 8378729151, 8251020505, 8122380364,
  7992796522, 7862290704, 7730833741, 7598360232, 7464910705, 7330458667, 7194966981, 7058461484, 6920881992, 6782263904,
  6642532798, 6501709848, 6359766233, 6216681100, 6072438506, 5927014144, 5780382501, 5632524641, 5483416889, 5333034703,
  5181354311, 5028343353, 4873997740, 4718262085, 4561104497, 4402491352, 4242386844, 4080752701, 3917549057, 3752732265,
  3586256797, 3418073202, 3248139907, 3076384908, 2902746249, 2727156722, 2549542601, 2369822960, 2187909098, 2003702128,
  1817096100, 1627959441, 1436150589, 1241506675, 1043837089, 842917879, 638475235, 430173797, 217585937, 0]

private def c171_out : List Nat :=
[0, 159518460, 318439424, 476762818, 634488566, 791616586, 948146794, 1104079100, 1259413409, 1414149622,
  1568287634, 1721827335, 1874768609, 2027111335, 2178855384, 2330000621, 2480546904, 2630494083, 2779842001, 2928590491,
  3076739377, 3224288492, 3371237679, 3517586791, 3663335694, 3808484262, 3953032377, 4096979930, 4240326819, 4383072950,
  4525218238, 4666762604, 4807705977, 4948048294, 5087789498, 5226929539, 5365468375, 5503405970, 5640742294, 5777477323,
  5913611041, 6049143436, 6184074503, 6318404242, 6452132659, 6585259766, 6717785581, 6849710128, 6981033434, 7111755533,
  7241876462, 7371396264, 7500314986, 7628632679, 7756349398, 7883465202, 8009980155, 8135894323, 8261207778, 8385920594,
  8510032848, 8633544621, 8756455998, 8878767067, 9000477918, 9121588643, 9242099338, 9362010103, 9481321039, 9600032248,
  9718143835, 9835655907, 9952568573, 10068881943, 10184596129, 10299711245, 10414227405, 10528144725, 10641463323, 10754183316,
  10866304823, 10977827964, 11088752858, 11199079626, 11308808388, 11417939265, 11526472377, 11634407845, 11741745790, 11848486330,
  11954629585, 12060175674, 12165124714, 12269476822, 12373232114, 12476390704, 12578952705, 12680918228, 12782287383, 12883060278,
  12983237019, 13082817712, 13181802468, 13280191394, 13377984594, 13475182170, 13571784218, 13667790834, 13763202108, 13858018127,
  13952238977, 14045864740, 14138895493, 14231331308, 14323172253, 14414418391, 14505069779, 14595126470, 14684588512, 14773455946,
  14861728808, 14949407128, 15036490930, 15122980232, 15208875045, 15294175375, 15378881220, 15462992574, 15546509422, 15629431741,
  15711759501, 15793492664, 15874631183, 15955175003, 16035124060, 16114478281, 16193237583, 16271401875, 16348971054, 16425945009,
  16502323617, 16578106746, 16653294252, 16727885980, 16801881763, 16875281423, 16948084767, 17020291591, 17091901677, 17162914795,
  17233330699, 17303149130, 17372369813, 17440992459, 17509016762, 17576442400, 17643269034, 17709496307, 17775123845, 17840151255,
  17904578124, 17968404019, 18031628488, 18094251056, 18156271226, 18217688478, 18278502267, 18338712023, 18398317150, 18457317024,
  18515710992, 18573498372, 18630678449, 18687250477, 18743213674, 18798567220, 18853310259, 18907441891, 18960961174, 19013867120,
  19066158690, 19117834792, 19168894276, 19219335931, 19269158477, 19318360558, 19366940736, 19414897479, 19462229146, 19508933967,
  19555013350, 19600468685, 19645301344, 19689513039, 19733105633, 19776080426, 19818438699, 19860181691, 19901310646, 19941826792,
  19981731338, 20021025474, 20059710348, 20097787113, 20135256907, 20172120847, 20208380033, 20244035520, 20279088318, 20313539473,
  20347390066, 20380641051, 20413293336, 20445347922, 20476805762, 20507667819, 20537935177, 20567608705, 20596689225, 20625177569,
  20653074607, 20680381132, 20707097919, 20733225725, 20758765286, 20783717320, 20808082556, 20831861703, 20855055422, 20877664353,
  20899689148, 20921130439, 20941988902, 20962265129, 20981959599, 21001072834, 21019605336, 21037558134, 21054931233, 21071725107,
  21087940208, 21103576970, 21118635804, 21133117102, 21147021234, 21160348550, 21173099343, 21185273920, 21196872567, 21207895547,
  21218343103, 21228215454, 21237512763, 21246235204, 21254382931, 21261956075, 21268954742, 21275378979, 21281228847, 21286504383,
  21291205601, 21295332490, 21298885015, 21301863116, 21304266709, 21306095643, 21307349784, 21308028971, 21308133016, 21307661707,
  21306614803, 21304992551, 21302795595, 21300023516, 21296675952, 21292752426, 21288252431, 21283175520, 21277521126, 21271288650,
  21264478019, 21257088568, 21249119599, 21240570383, 21231440156, 21221728122, 21211433448, 21200555368, 21189092979, 21177045340,
  21164411474, 21151190472, 21137381278, 21122982799, 21107994009, 21092413731, 21076241083, 21059474914, 21042113914, 21024156728,
  21005601955, 20986448146, 20966693925, 20946337745, 20925378006, 20903813057, 20881641191, 20858860779, 20835470002, 20811466982,
  20786849781, 20761616599, 20735765475, 20709294079, 20682200330, 20654482005, 20626136677, 20597162084, 20567555625, 20537314921,
  20506437173, 20474919721, 20442759752, 20409954348, 20376500515, 20342395134, 20307634955, 20272216636, 20236136717, 20199391614,
  20161977625, 20123890881, 20085127511, 20045683343, 20005554042, 19964735104, 19923221840, 19881009365, 19838092589, 19794466198,
  19750124642, 19705062114, 19659272598, 19612749692, 19565486669, 19517476449, 19468711562, 19419184108, 19368885715, 19317807481,
  19265939937, 19213272900, 19159795419, 19105495653, 19050360718, 18994376493, 18937527341, 18879795753, 18821161823, 18761601600,
  18701655307, 18641321213, 18580597578, 18519544241, 18458188448, 18396435778, 18334284428, 18271728309, 18208769846, 18145407180,
  18081638431, 18017461698, 17952870674, 17887867810, 17822451145, 17756618698, 17690368467, 17623693906, 17556588386, 17489058949,
  17421112722, 17352729094, 17283901206, 17214645605, 17144955400, 17074833130, 17004300484, 16933321687, 16861889595, 16790006700,
  16717680429, 16644898577, 16571658714, 16497958372, 16423795073, 16349166297, 16274074599, 16198517429, 16122487034, 16045980758,
  15969001189, 15891545639, 15813622027, 15735216972, 15656311486, 15576913509, 15497020156, 15416722121, 15335845100, 15254469376,
  15172591934, 15090209719, 15007319632, 14923918532, 14840003234, 14755570509, 14670611178, 14585127826, 14499117081, 14412575522,
  14325499679, 14237886028, 14149724803, 14061018574, 13971763655, 13881956317, 13791592747, 13700662620, 13609168491, 13517106391,
  13424472261, 13331261988, 13237471392, 13143096225, 13048132167, 12952567899, 12856405889, 12759641594, 12662270390, 12564287572,
  12465688353, 12366555634, 12266957788, 12166713471, 12065832289, 11964293957, 11862092970, 11759239108, 11655711277, 11551503676,
  11446705417, 11341215299, 11235027135, 11128134642, 11020531375, 10912210771, 10803166145, 10693407786, 10582911524, 10471670229,
  10359676576, 10246941110, 10133438143, 10019159875, 9904117005, 9788282585, 9671705797, 9554339772, 9436156243, 9317146194,
  9197300335, 9076609157, 8955083758, 8832693214, 8709427230, 8585275251, 8460226383, 8334291922, 8207437838, 8079652259,
  7950922979, 7821271723, 7690669323, 7559050376, 7426455411, 7292857935, 7158220811, 7022569876, 6885844946, 6748081420,
  6609204876, 6469236488, 6328147435, 6185916864, 6042528832, 5897959033, 5752181952, 5605178654, 5456925465, 5307397841,
  5156572011, 5004415616, 4850924565, 4696043472, 4539740446, 4381981863, 4222731917, 4061952336, 3899603254, 3735641024,
  3570020118, 3402691085, 3233612352, 3062711915, 2889927818, 2715192853, 2538433294, 2359568215, 2178508915, 1995156507,
  1809405041, 1621122944, 1430168654, 1236379302, 1039564278, 839499630, 635911548, 428464672, 216731374, 0]

private def c172_m0 : List Nat :=
[0, 157887923, 315184466, 471889560, 628003132, 783525102, 938455387, 1092793897, 1246540536, 1399695203,
  1552257790, 1704228182, 1855606257, 2006391885, 2156584929, 2306185241, 2455192666, 2603607057, 2751428275, 2898656191,
  3045290683, 3191331639, 3336778960, 3481632554, 3625892336, 3769558229, 3912630163, 4055108075, 4196991910, 4338281619,
  4478977161, 4619078500, 4758585607, 4897498460, 5035817043, 5173541345, 5310671362, 5447207095, 5583148552, 5718495744,
  5853248689, 5987407410, 6120971935, 6253942297, 6386318534, 6518100690, 6649288813, 6779882955, 6909883172, 7039289524,
  7168102076, 7296320896, 7423946056, 7550977631, 7677415700, 7803260346, 7928511653, 8053169710, 8177234608, 8300706441,
  8423585307, 8545871306, 8667564540, 8788665113, 8909173131, 9029088706, 9148411948, 9267142969, 9385281884, 9502828809,
  9619783861, 9736147158, 9851918821, 9967098971, 10081687729, 10195685218, 10309091562, 10421906885, 10534131311, 10645764965,
  10756807972, 10867260457, 10977122545, 11086394361, 11195076029, 11303167673, 11410669416, 11517581382, 11623903691, 11729636465,
  11834779823, 11939333884, 12043298765, 12146674582, 12249461448, 12351659475, 12453268774, 12554289452, 12654721615, 12754565370,
  12853820826, 12952488090, 13050567265, 13148058450, 13244961742, 13341277233, 13437005013, 13532145166, 13626697775, 13720662920,
  13814040675, 13906831109, 13999034288, 14090650271, 14181679112, 14272120860, 14361975559, 14451243246, 14539923954, 14628017708,
  14715524528, 14802444428, 14888777414, 14974523486, 15059682639, 15144254861, 15228240132, 15311638425, 15394449704, 15476673925,
  15558311036, 15639360976, 15719823676, 15799699057, 15878987030, 15957687498, 16035800353, 16113325477, 16190262741, 16266612007,
  16342373126, 16417545936, 16492130263, 16566125923, 16639532717, 16712350435, 16784578852, 16856217732, 16927266823, 16997725859,
  17067594560, 17136872629, 17205559755, 17273655609, 17341159846, 17408072104, 17474392002, 17540119141, 17605253102, 17669793446,
  17733739715, 17797091429, 17859848085, 17922009158, 17983574097, 18044542328, 18104913249, 18164686231, 18223860617, 18282435720,
  18340410821, 18397785170, 18454557981, 18510728431, 18566295660, 18621258766, 18675616805, 18729368785, 18782513666, 18835050355,
  18886977702, 18938294495, 18988999455, 19039091227, 19088568375, 19137429369, 19185672573, 19233296223, 19280301685, 19326690309,
  19372463427, 19417622352, 19462168738, 19506104389, 19549430547, 19592148438, 19634259246, 19675764161, 19716664355, 19756960983,
  19796655182, 19835748046, 19874240677, 19912134159, 19949429558, 19986127922, 20022230255, 20057737517, 20092650703, 20126970844,
  20160698844, 20193835564, 20226381954, 20258338920, 20289707376, 20320488359, 20350682690, 20380291144, 20409314506, 20437753601,
  20465609177, 20492881963, 20519572670, 20545681991, 20571210600, 20596159182, 20620528403, 20644318880, 20667531211, 20690166005,
  20712223853, 20733705388, 20754611162, 20774941612, 20794697220, 20813878449, 20832486284, 20850520693, 20867982111, 20884870952,
  20901187610, 20916932460, 20932105854, 20946708126, 20960739587, 20974200495, 20987091120, 20999411712, 21011162499, 21022343687,
  21032955461, 21042997948, 21052471289, 21061375603, 21069710986, 21077477513, 21084675196, 21091304064, 21097364122, 21102855351,
  21107777709, 21112131129, 21115915520, 21119130767, 21121776689, 21123853121, 21125359872, 21126296726, 21126663440, 21126459745,
  21125685856, 21124342384, 21122428881, 21119944959, 21116890114, 21113263813, 21109065582, 21104294828, 21098950927, 21093033777,
  21086542689, 21079476942, 21071835781, 21063618420, 21054824038, 21045451780, 21035500856, 21024970341, 21013859273, 21002166653,
  20989891549, 20977032885, 20963589547, 20949560489, 20934944514, 20919740718, 20903947930, 20887564821, 20870590019, 20853022104,
  20834859609, 20816101142, 20796745137, 20776789979, 20756234000, 20735075479, 20713312770, 20690944039, 20667967394, 20644380883,
  20620182691, 20595370844, 20569943000, 20543897066, 20517230807, 20489941785, 20462027726, 20433486021, 20404314280, 20374509695,
  20344069597, 20312991166, 20281271476, 20248907526, 20215896191, 20182234215, 20147918253, 20112944840, 20077310388, 20041011194,
  20004043386, 19966403092, 19928086140, 19889088197, 19849404759, 19809031142, 19767962465, 19726193644, 19683719370, 19640534102,
  19596632043, 19552007187, 19506653145, 19460563205, 19413730303, 19366146988, 19317805382, 19268697136, 19218813375, 19168144660,
  19116680842, 19064411007, 19011323359, 18957405061, 18902642050, 18847018751, 18790517732, 18733119174, 18674799237, 18616094935,
  18557004564, 18497526392, 18437658679, 18377461264, 18316961393, 18256064644, 18194769215, 18133069017, 18070966476, 18008459732,
  17945546904, 17882226093, 17818490990, 17754344047, 17689783304, 17624806778, 17559412468, 17493593829, 17427344230, 17360670715,
  17293580410, 17226052703, 17158080737, 17089681058, 17020846775, 16951580426, 16881903702, 16811780827, 16741204657, 16670177684,
  16598707335, 16526781405, 16454397464, 16381553044, 16308245667, 16234472813, 16160237036, 16085535788, 16010361315, 15934710961,
  15858587314, 15781987685, 15704919995, 15627370861, 15549321297, 15470779241, 15391741810, 15312299696, 15232278596, 15151758794,
  15070737274, 14989210980, 14907176815, 14824631637, 14741572261, 14657995458, 14573892049, 14489264618, 14404109794, 14318424157,
  14232204235, 14145446505, 14058141202, 13970290894, 13881891896, 13792940479, 13703432831, 13613358625, 13522720417, 13431514239,
  13339736030, 13247381678, 13154447003, 13060927758, 12966819622, 12872111275, 12776805187, 12680896813, 12584381531, 12487254635,
  12389511338, 12291234541, 12192492617, 12093104221, 11993078961, 11892396551, 11791051485, 11689053544, 11586381634, 11483029955,
  11379087617, 11274453421, 11169121179, 11063084608, 10956337263, 10848872581, 10740683876, 10631781439, 10522141098, 10411755724,
  10300617992, 10188738448, 10076091403, 9962669057, 9848482108, 9733503609, 9617782743, 9501272639, 9383945032, 9265790904,
  9146800966, 9026965710, 8906296233, 8784761610, 8662351547, 8539055490, 8414862543, 8289784003, 8163785840, 8036856182,
  7908982824, 7780187490, 7650441011, 7519677986, 7387938943, 7255197389, 7121416187, 6986621174, 6850752165, 6713844560,
  6575823937, 6436711470, 6296478339, 6155103689, 6012571579, 5868857701, 5723936542, 5577789166, 5430391898, 5281720195,
  5131750287, 4980449813, 4827814684, 4673789512, 4518342407, 4361439745, 4203045720, 4043122060, 3881628900, 3718522592,
  3553757608, 3387284496, 3219061684, 3049017169, 2877088993, 2703209950, 2527306312, 2349297155, 2169093777, 1986597291,
  1801701746, 1614275571, 1424177203, 1231243772, 1035284670, 836075943, 633343783, 426752829, 215875453, 0]

private def c172_out : List Nat :=
[0, 157886885, 315182395, 471886460, 627999007, 783519957, 938449227, 1092786726, 1246532359, 1399686025,
  1552247615, 1704217015, 1855594102, 2006378747, 2156570812, 2306170151, 2455176607, 2603590034, 2751410293, 2898637254,
  3045270796, 3191310807, 3336757188, 3481609846, 3625868697, 3769533664, 3912604677, 4055081673, 4196964597, 4338253400,
  4478948041, 4619048484, 4758554700, 4897466667, 5035784369, 5173507796, 5310636943, 5447171811, 5583112407, 5718458744,
  5853210839, 5987368715, 6120932400, 6253901926, 6386277333, 6518058664, 6649245967, 6779839294, 6909838701, 7039244249,
  7168056002, 7296274029, 7423898401, 7550929193, 7677366484, 7803210357, 7928460896, 8053118190, 8177182331, 8300653412,
  8423531531, 8545816789, 8667509287, 8788609129, 8909116421, 9029031275, 9148353802, 9267084114, 9385222325, 9502768551,
  9619722909, 9736085518, 9851856498, 9967035970, 10081624056, 10195620878, 10309026560, 10421841226, 10534065001, 10645698009,
  10756740375, 10867192225, 10977053683, 11086324874, 11195005923, 11303096953, 11410598088, 11517509450, 11623831161, 11729563342,
  11834706113, 11939259592, 12043223897, 12146599142, 12249385442, 12351582909, 12453191652, 12554211780, 12654643399, 12754486615,
  12853741537, 12952408272, 13050486923, 13147977590, 13244880369, 13341195353, 13436922630, 13532062286, 13626614404, 13720579062,
  13813956336, 13906746295, 13998949003, 14090564521, 14181592902, 14272034195, 14361888444, 14451155687, 14539835956, 14627929277,
  14715435669, 14802355146, 14888687714, 14974433374, 15059592120, 15144163940, 15228148814, 15311546715, 15394357607, 15476581447,
  15558218182, 15639267751, 15719730085, 15799605105, 15878892723, 15957592841, 16035705351, 16113230135, 16190167065, 16266516002,
  16342276796, 16417449286, 16492033299, 16566028649, 16639435139, 16712252558, 16784480681, 16856119272, 16927168079, 16997626837,
  17067495264, 17136773064, 17205459926, 17273555521, 17341059505, 17407971514, 17474291168, 17540018068, 17605151795, 17669691911,
  17733637957, 17796989452, 17859745895, 17921906759, 17983471495, 18044439527, 18104810254, 18164583047, 18223757249, 18282332172,
  18340307099, 18397681278, 18454453924, 18510624214, 18566191288, 18621154244, 18675512137, 18729263976, 18782408721, 18834945279,
  18886872500, 18938189172, 18988894015, 19038985675, 19088462716, 19137323608, 19185566715, 19233190272, 19280195646, 19326584186,
  19372357225, 19417516076, 19462062393, 19505997978, 19549324075, 19592041910, 19634152666, 19675657533, 19716557684, 19756854273,
  19796548438, 19835641273, 19874133879, 19912027340, 19949322722, 19986021073, 20022123398, 20057630656, 20092543842, 20126863987,
  20160591995, 20193728727, 20226275133, 20258232119, 20289600600, 20320381611, 20350575974, 20380184464, 20409207867, 20437647006,
  20465502630, 20492775468, 20519466231, 20545575612, 20571104285, 20596052934, 20620422226, 20644212777, 20667425186, 20690060062,
  20712117996, 20733599621, 20754505488, 20774836035, 20794591744, 20813773076, 20832381018, 20850415538, 20867877070, 20884766029,
  20901082809, 20916827783, 20932001305, 20946603708, 20960635304, 20974096350, 20986987117, 20999307854, 21011058789, 21022240128,
  21032852056, 21042894700, 21052368202, 21061272680, 21069608231, 21077374928, 21084572785, 21091201830, 21097262068, 21102753481,
  21107676025, 21112029634, 21115814218, 21119029660, 21121675780, 21123752413, 21125259368, 21126196429, 21126563353, 21126359871,
  21125586198, 21124242944, 21122329663, 21119845966, 21116791349, 21113165278, 21108967280, 21104196761, 21098853099, 21092936191,
  21086445348, 21079379848, 21071738937, 21063521828, 21054727701, 21045355701, 21035405038, 21024874786, 21013763983, 21002071631,
  20989796798, 20976938408, 20963495346, 20949466566, 20934850871, 20919647358, 20903854856, 20887472036, 20870497525, 20852929903,
  20834767704, 20816009535, 20796653831, 20776698976, 20756143302, 20734985089, 20713222690, 20690854272, 20667877942, 20644291748,
  20620093875, 20595282350, 20569854830, 20543809222, 20517143291, 20489854600, 20461940874, 20433399504, 20404228100, 20374423854,
  20343984097, 20312906009, 20281186665, 20248823063, 20215812078, 20182150455, 20147834847, 20112861790, 20077227697, 20040928863,
  20003961417, 19966321487, 19928004901, 19889007326, 19849324259, 19808951014, 19767882711, 19726114266, 19683640371, 19640455484,
  19596553807, 19551929335, 19506575679, 19460486127, 19413653616, 19366070693, 19317729481, 19268621631, 19218738268, 19168069953,
  19116606536, 19064337104, 19011249861, 18957331970, 18902569367, 18846946478, 18790445871, 18733047727, 18674728205, 18616024319,
  18556934363, 18497456606, 18437589308, 18377392308, 18316892852, 18255996519, 18194701506, 18133001724, 18070899598, 18008393269,
  17945480857, 17882160461, 17818425774, 17754279247, 17689718919, 17624742809, 17559348915, 17493530691, 17427281508, 17360608408,
  17293518518, 17225991227, 17158019676, 17089620412, 17020786544, 16951520611, 16881844302, 16811721842, 16741146087, 16670119529,
  16598649595, 16526724080, 16454340554, 16381496549, 16308189587, 16234417148, 16160181787, 16085480954, 16010306896, 15934656957,
  15858533725, 15781934512, 15704867237, 15627318519, 15549269370, 15470727730, 15391690714, 15312249016, 15232228332, 15151708945,
  15070687840, 14989161962, 14907128212, 14824583449, 14741524488, 14657948100, 14573845106, 14489218091, 14404063683, 14318378461,
  14232158955, 14145401641, 14058096753, 13970246861, 13881848279, 13792897278, 13703390045, 13613316255, 13522678463, 13431472700,
  13339694906, 13247340970, 13154406711, 13060887881, 12966780160, 12872072229, 12776766556, 12680858598, 12584343731, 12487217250,
  12389474368, 12291197986, 12192456477, 12093068497, 11993043652, 11892361657, 11791017006, 11689019481, 11586347986, 11482996722,
  11379054799, 11274421018, 11169089191, 11063053035, 10956306105, 10848841838, 10740653549, 10631751527, 10522111602, 10411726644,
  10300589327, 10188710198, 10076063568, 9962641637, 9848455104, 9733477021, 9617756570, 9501246882, 9383919690, 9265765977,
  9146776455, 9026941614, 8906272552, 8784738345, 8662328698, 8539033056, 8414840525, 8289762401, 8163764654, 8036835412,
  7908962469, 7780167550, 7650421487, 7519658877, 7387920249, 7255179110, 7121398323, 6986603725, 6850735132, 6713827943,
  6575807736, 6436695685, 6296462969, 6155088735, 6012557040, 5868843577, 5723922833, 5577775872, 5430379019, 5281707732,
  5131738239, 4980438180, 4827803466, 4673778710, 4518332021, 4361429775, 4203036166, 4043112922, 3881620177, 3718514284,
  3553749715, 3387277019, 3219054623, 3049010523, 2877082763, 2703204135, 2527300913, 2349292171, 2169089208, 1986593137,
  1801698008, 1614272248, 1424174295, 1231241280, 1035282593, 836074282, 633342537, 426751998, 215875037, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 529 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 399 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95260308 95998760 1000000 tailC_130_1024 399 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 257862765784 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    257862765784 * 738452 ^ 80 ≤ 8 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 8 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 529, (runPrimalTours 529 130 1024 80 (gsInitList180 529)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 529) (b := 130) (epsP := 1024) (s_sub_b := 399) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95260308) (bp := 95998760) (p := 738452) (q := 1000000)
    (D := 1000000000) (A := 257862765784) (B := 8) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 529 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 359) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 529 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 358) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 529 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 357) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 529 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 357) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 529 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 529 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 529 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 529 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 529 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 529 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 529 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 529 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 157886881 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 529 W14_D_FIN W14_EPS_172 (runCone 529 w14OuterCone c172_out) = 157886881 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 157886881 D24 (1105421 * 1105421) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 529 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 529 529 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 529 529 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 529, (gsSchedUQ24_180 529 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 529 w14OuterStages = (runPrimalTours 529 172 W14_EPS_172 24 (runPrimalTours 529 171 W14_EPS_172 2 (runPrimalTours 529 170 W14_EPS_172 6 (runPrimalTours 529 130 W14_EPS_PRE 80 (gsInitList180 529))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 529 w14OuterStages = (runPrimalTours 529 172 44000 24 (runPrimalTours 529 171 44000 2 (runPrimalTours 529 170 44000 6 (runPrimalTours 529 130 1024 80 (gsInitList180 529))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 529, (runPrimalTours 529 170 44000 6 (runPrimalTours 529 130 1024 80 (gsInitList180 529))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 529, (runPrimalTours 529 171 44000 2 (runPrimalTours 529 170 44000 6 (runPrimalTours 529 130 1024 80 (gsInitList180 529)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 529 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 529) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 529) (le_refl 529)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 529) (le_refl 529)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 157886881 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 529 W14_D_FIN W14_EPS_172
            (runCone 529 w14OuterCone (gsSchedUQ24_180 529 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 529 W14_D_FIN W14_EPS_172 (runCone 529 w14OuterCone c172_out) := hmono_n
      _ = 157886881 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((157886881 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1105421 * 1105421 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
