import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 393` Hermite Multiplier (`gamma = 34003120 / 1000000 = 34.003120`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `118328103` (`gamma_exact = 34.003120 <= 34.003120`).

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
def W14_GAMMA_NUM : Nat := 34003120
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
[0, 990148096, 1975244416, 2955288960, 3930281728, 4900222720, 5865111936, 6824949376, 7779735040, 8729468928,
  9674151040, 10613781376, 11548359936, 12477886720, 13402361728, 14321784960, 15236156416, 16145476096, 17049744000, 17948960128,
  18843124480, 19732237056, 20616297856, 21495306880, 22369264128, 23238169600, 24102023296, 24960825216, 25814575360, 26663273728,
  27506920320, 28345515136, 29179058176, 30007549440, 30830988928, 31649376640, 32462712576, 33270996736, 34074229120, 34872409728,
  35665538560, 36453615616, 37236640896, 38014614400, 38787536128, 39555406080, 40318224256, 41075990656, 41828705280, 42576368128,
  43318979200, 44056538496, 44789046016, 45516501760, 46238905728, 46956257920, 47668558336, 48375806976, 49078003840, 49775148928,
  50467242240, 51154283776, 51836273536, 52513211520, 53185097728, 53851932160, 54513714816, 55170445696, 55822124800, 56468752128,
  57110327680, 57746851456, 58378323456, 59004743680, 59626112128, 60242428800, 60853693696, 61459906816, 62061068160, 62657177728,
  63248235520, 63834241536, 64415195776, 64991098240, 65561948928, 66127747840, 66688494976, 67244190336, 67794833920, 68340425728,
  68880965760, 69416454016, 69946890496, 70472275200, 70992608128, 71507889280, 72018118656, 72523296256, 73023422080, 73518496128,
  74008518400, 74493488896, 74973407616, 75448274560, 75918089728, 76382853120, 76842564736, 77297224576, 77746832640, 78191388928,
  78630893440, 79065346176, 79494747136, 79919096320, 80338393728, 80752639360, 81161833216, 81565975296, 81965065600, 82359104128,
  82748090880, 83132025856, 83510909056, 83884740480, 84253520128, 84617248000, 84975924096, 85329548416, 85678120960, 86021641728,
  86360110720, 86693527936, 87021893376, 87345207040, 87663468928, 87976679040, 88284837376, 88587943936, 88885998720, 89179001728,
  89466952960, 89749852416, 90027700096, 90300496000, 90568240128, 90830932480, 91088573056, 91341161856, 91588698880, 91831184128,
  92068617600, 92300999296, 92528329216, 92750607360, 92967833728, 93180008320, 93387131136, 93589202176, 93786221440, 93978188928,
  94165104640, 94346968576, 94523780736, 94695541120, 94862249728, 95023906560, 95180511616, 95332064896, 95478566400, 95620016128,
  95756414080, 95887760256, 96014054656, 96135297280, 96251488128, 96362627200, 96468714496, 96569750016, 96665733760, 96756665728,
  96842545920, 96923374336, 96999150976, 97069875840, 97135548928, 97196170240, 97251739776, 97302257536, 97347723520, 97388137728,
  97423500160, 97453810816, 97479069696, 97499276800, 97514432128, 97524535680, 97529587456, 97529587456, 97524535680, 97514432128,
  97499276800, 97479069696, 97453810816, 97423500160, 97388137728, 97347723520, 97302257536, 97251739776, 97196170240, 97135548928,
  97069875840, 96999150976, 96923374336, 96842545920, 96756665728, 96665733760, 96569750016, 96468714496, 96362627200, 96251488128,
  96135297280, 96014054656, 95887760256, 95756414080, 95620016128, 95478566400, 95332064896, 95180511616, 95023906560, 94862249728,
  94695541120, 94523780736, 94346968576, 94165104640, 93978188928, 93786221440, 93589202176, 93387131136, 93180008320, 92967833728,
  92750607360, 92528329216, 92300999296, 92068617600, 91831184128, 91588698880, 91341161856, 91088573056, 90830932480, 90568240128,
  90300496000, 90027700096, 89749852416, 89466952960, 89179001728, 88885998720, 88587943936, 88284837376, 87976679040, 87663468928,
  87345207040, 87021893376, 86693527936, 86360110720, 86021641728, 85678120960, 85329548416, 84975924096, 84617248000, 84253520128,
  83884740480, 83510909056, 83132025856, 82748090880, 82359104128, 81965065600, 81565975296, 81161833216, 80752639360, 80338393728,
  79919096320, 79494747136, 79065346176, 78630893440, 78191388928, 77746832640, 77297224576, 76842564736, 76382853120, 75918089728,
  75448274560, 74973407616, 74493488896, 74008518400, 73518496128, 73023422080, 72523296256, 72018118656, 71507889280, 70992608128,
  70472275200, 69946890496, 69416454016, 68880965760, 68340425728, 67794833920, 67244190336, 66688494976, 66127747840, 65561948928,
  64991098240, 64415195776, 63834241536, 63248235520, 62657177728, 62061068160, 61459906816, 60853693696, 60242428800, 59626112128,
  59004743680, 58378323456, 57746851456, 57110327680, 56468752128, 55822124800, 55170445696, 54513714816, 53851932160, 53185097728,
  52513211520, 51836273536, 51154283776, 50467242240, 49775148928, 49078003840, 48375806976, 47668558336, 46956257920, 46238905728,
  45516501760, 44789046016, 44056538496, 43318979200, 42576368128, 41828705280, 41075990656, 40318224256, 39555406080, 38787536128,
  38014614400, 37236640896, 36453615616, 35665538560, 34872409728, 34074229120, 33270996736, 32462712576, 31649376640, 30830988928,
  30007549440, 29179058176, 28345515136, 27506920320, 26663273728, 25814575360, 24960825216, 24102023296, 23238169600, 22369264128,
  21495306880, 20616297856, 19732237056, 18843124480, 17948960128, 17049744000, 16145476096, 15236156416, 14321784960, 13402361728,
  12477886720, 11548359936, 10613781376, 9674151040, 8729468928, 7779735040, 6824949376, 5865111936, 4900222720, 3930281728,
  2955288960, 1975244416, 990148096, 0]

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
[0, 142506170, 284292298, 425358195, 565703658, 705328465, 844232379, 982415179, 1119876664, 1256616648,
  1392634964, 1527931459, 1662505996, 1796358459, 1929488743, 2061896757, 2193582425, 2324545684, 2454786487, 2584304798,
  2713100595, 2841173867, 2968524617, 3095152859, 3221058617, 3346241928, 3470702838, 3594441404, 3717457693, 3839751780,
  3961323750, 4082173697, 4202301723, 4321707938, 4440392460, 4558355413, 4675596929, 4792117146, 4907916209, 5022994268,
  5137351480, 5250988005, 5363904009, 5476099662, 5587575138, 5698330616, 5808366276, 5917682309, 6026278916, 6134156301,
  6241314669, 6347754225, 6453475175, 6558477725, 6662762081, 6766328449, 6869177038, 6971308056, 7072721708, 7173418199,
  7273397729, 7372660496, 7471206694, 7569036515, 7666150147, 7762547772, 7858229568, 7953195709, 8047446363, 8140981692,
  8233801852, 8325906993, 8417297261, 8507972795, 8597933727, 8687180178, 8775712263, 8863530085, 8950633739, 9037023311,
  9122698875, 9207660494, 9291908219, 9375442090, 9458262135, 9540368368, 9621760790, 9702439389, 9782404139, 9861654998,
  9940191908, 10018014794, 10095123565, 10171518112, 10247198308, 10322164007, 10396415044, 10469951232, 10542772364, 10614878211,
  10686268521, 10756943019, 10826901405, 10896143354, 10964668513, 11032476502, 11099566914, 11165939310, 11231593222, 11296528151,
  11360743562, 11424238886, 11487013517, 11549066810, 11610398081, 11671006603, 11730891604, 11790052268, 11848487729, 11906197070,
  11963179320, 12019433451, 12074958373, 12129752933, 12183815908, 12237146003, 12289741843, 12341601968, 12392724828, 12443108771,
  12492752036, 12541652742, 12589808872, 12637218256, 12683878550, 12729787199, 12774946327, 12819358101, 12863024569, 12905947617,
  12948129179, 12989571150, 13030276109, 13070245274, 13109480472, 13147983492, 13185756086, 13222799969, 13259116818, 13294708274,
  13329575939, 13363721332, 13397145982, 13429851379, 13461838975, 13493110185, 13523666386, 13553508869, 13582638934, 13611057845,
  13638766825, 13665767060, 13692059647, 13717645694, 13742526270, 13766702405, 13790175090, 13812945275, 13835013870, 13856381746,
  13877049679, 13897018459, 13916288835, 13934861514, 13952737162, 13969916403, 13986400493, 14002191206, 14017288907, 14031694031,
  14045406854, 14058427609, 14070756601, 14082393971, 14093339814, 14103594911, 14113159256, 14122032798, 14130215438, 14137707026,
  14144507365, 14150616208, 14156033388, 14160758553, 14164791301, 14168131175, 14170777804, 14172730621, 14173989004, 14174552419,
  14174420127, 14173591775, 14172066651, 14169843833, 14166922334, 14163301105, 14158979032, 14153955095, 14148228043, 14141796557,
  14134659246, 14126814646, 14118261392, 14108997868, 14099022378, 14088333147, 14076928579, 14064806868, 14051965717, 14038403160,
  14024117041, 14009104937, 13993364642, 13976893503, 13959689161, 13941748703, 13923069401, 13903648326, 13883482413, 13862568496,
  13840903249, 13818483173, 13795304653, 13771363919, 13746657041, 13721179938, 13694928310, 13667897861, 13640083901, 13611481532,
  13582085635, 13551890856, 13520891588, 13489081962, 13456455818, 13423006695, 13388727800, 13353612076, 13317651967, 13280839499,
  13243166243, 13204623271, 13165201102, 13124889649, 13083678142, 13041555084, 12998508057, 12954523655, 12909587327, 12863683176,
  12816793716, 12768899506, 12719978702, 12670006393, 12618952883, 12567423724, 12515426840, 12462948850, 12409970771, 12356500544,
  12302535289, 12248165700, 12193217478, 12137770908, 12081822979, 12025370637, 11968410788, 11910940293, 11852955971, 11794454595,
  11735426990, 11675875744, 11615797489, 11555188807, 11494046232, 11432366243, 11370139078, 11307367310, 11244047258, 11180175196,
  11115747316, 11050753296, 10985195695, 10919070549, 10852373802, 10785101346, 10717249006, 10648812538, 10579787627, 10510162958,
  10439941004, 10369117227, 10297687009, 10225645649, 10152988365, 10079798065, 10006143126, 9931842209, 9856904927, 9781311001,
  9705054931, 9628146504, 9550564632, 9472303521, 9393452288, 9313909741, 9233669699, 9152725886, 9071071865, 8988701080,
  8905606853, 8821799482, 8737254805, 8651965700, 8565924850, 8479142811, 8391593903, 8303270335, 8214182816, 8124304408,
  8033684304, 7942275645, 7850050175, 7756998889, 7663112510, 7568381541, 7472817092, 7376388251, 7279084738, 7180896011,
  7081811191, 6981841588, 6880953189, 6779134138, 6676372246, 6572689255, 6468056014, 6362407141, 6255783185, 6148157672,
  6039493488, 5929816493, 5819066525, 5707279010, 5594379551, 5480389350, 5365279615, 5249029523, 5131623165, 5013036267,
  4893243351, 4772225521, 4649959142, 4526419714, 4401583513, 4275418229, 4147919824, 4019032968, 3888725832, 3756964858,
  3623714312, 3488935999, 3352590139, 3214633178, 3075019690, 2933700336, 2790633669, 2645747827, 2498981010, 2350266190,
  2199529846, 2046691288, 1891662090, 1734343691, 1574630531, 1412391515, 1247485679, 1079750919, 908997651, 735003353,
  557496365, 376144908, 190528517, 0]

private def eVec130 : List Nat :=
[0, 13164836, 26252165, 39261476, 52192267, 65044041, 77816307, 90508589, 103120420, 115651347,
  128100929, 140468734, 152754344, 164957352, 177077360, 189113984, 201066849, 212935591, 224719856, 236419301,
  248033594, 259562413, 271005444, 282362385, 293632943, 304816835, 315913787, 326923534, 337845821, 348680401,
  359427038, 370085503, 380655576, 391137046, 401529711, 411833376, 422047855, 432172971, 442208552, 452154438,
  462010475, 471776515, 481452419, 491038057, 500533304, 509938043, 519252164, 528475565, 537608151, 546649831,
  555600524, 564460155, 573228654, 581905959, 590492013, 598986768, 607390178, 615702207, 623922822, 632051999,
  640089716, 648035960, 655890722, 663653999, 671325793, 678906112, 686394969, 693792383, 701098376, 708312977,
  715436220, 722468143, 729408788, 736258205, 743016445, 749683565, 756259627, 762744698, 769138847, 775442149,
  781654684, 787776534, 793807787, 799748533, 805598869, 811358893, 817028708, 822608421, 828098142, 833497986,
  838808069, 844028513, 849159442, 854200985, 859153273, 864016439, 868790623, 873475964, 878072607, 882580699,
  887000390, 891331832, 895575182, 899730599, 903798243, 907778278, 911670873, 915476196, 919194418, 922825715,
  926370264, 929828244, 933199837, 936485226, 939684599, 942798143, 945826050, 948768513, 951625727, 954397888,
  957085196, 959687852, 962206059, 964640022, 966989948, 969256045, 971438523, 973537595, 975553474, 977486375,
  979336516, 981104116, 982789393, 984392570, 985913871, 987353518, 988712141, 989990362, 991188801, 992308070,
  993348779, 994311533, 995196930, 996005566, 996738032, 997394912, 997976790, 998484241, 998917838, 999278149,
  999565739, 999781166, 999924985, 999997748, 1000000000, 999932285, 999795140, 999589100, 999314694, 998972449,
  998562886, 998086523, 997543874, 996935449, 996261754, 995523290, 994720557, 993854048, 992924255, 991931663,
  990876756, 989760013, 988581910, 987342920, 986043509, 984684144, 983265285, 981787389, 980250912, 978656304,
  977004011, 975294478, 973528144, 971705448, 969826822, 967892696, 965903498, 963859651, 961761576, 959609689,
  957404405, 955146134, 952835284, 950472260, 948057462, 945591289, 943074136, 940506396, 937888457, 935220706,
  932503525, 929737296, 926922395, 924059196, 921148072, 918189390, 915183518, 912130817, 909031648, 905886368,
  902695332, 899458893, 896177398, 892851196, 889480629, 886066040, 882607766, 879106144, 875561506, 871974185,
  868344509, 864672802, 860959390, 857204591, 853408725, 849572108, 845695053, 841777870, 837820870, 833824358,
  829788637, 825714011, 821600777, 817449233, 813259674, 809032391, 804767676, 800465816, 796127097, 791751802,
  787340213, 782892609, 778409266, 773890461, 769336465, 764747550, 760123983, 755466033, 750773962, 746048033,
  741288508, 736495643, 731669697, 726810923, 721919573, 716995899, 712040149, 707052570, 702033407, 696982902,
  691901296, 686788830, 681645740, 676472261, 671268629, 666064997, 660861365, 655657733, 650454101, 645250469,
  640046837, 634843205, 629639573, 624435941, 619232309, 614028677, 608825045, 603621413, 598417781, 593214149,
  588010517, 582806885, 577603253, 572399621, 567195989, 561992357, 556788725, 551585093, 546381461, 541177829,
  535974197, 530770565, 525566933, 520363300, 515159667, 509956034, 504752401, 499548768, 494345135, 489141502,
  483937869, 478734236, 473530603, 468326970, 463123337, 457919704, 452716071, 447512438, 442308805, 437105172,
  431901539, 426697906, 421494273, 416290640, 411087007, 405883374, 400679741, 395476108, 390272475, 385068842,
  379865209, 374661576, 369457943, 364254310, 359050677, 353847044, 348643411, 343439778, 338236145, 333032512,
  327828879, 322625246, 317421613, 312217980, 307014347, 301810714, 296607081, 291403448, 286199815, 280996182,
  275792549, 270588916, 265385283, 260181650, 254978017, 249774384, 244570751, 239367118, 234163485, 228959852,
  223756219, 218552586, 213348953, 208145320, 202941687, 197738054, 192534421, 187330788, 182127155, 176923522,
  171719889, 166516256, 161312623, 156108990, 150905357, 145701724, 140498091, 135294458, 130090825, 124887192,
  119683559, 114479926, 109276293, 104072660, 98869027, 93665394, 88461761, 83258128, 78054495, 72850862,
  67647229, 62443596, 57239963, 52036330, 46832697, 41629064, 36425431, 31221798, 26018165, 20814532,
  15610899, 10407266, 5203633, 0]

private def u130 : List Nat :=
[0, 142506171, 284292299, 425358197, 565703660, 705328468, 844232382, 982415182, 1119876668, 1256616652,
  1392634968, 1527931464, 1662506001, 1796358465, 1929488749, 2061896763, 2193582432, 2324545691, 2454786494, 2584304806,
  2713100603, 2841173876, 2968524626, 3095152868, 3221058627, 3346241938, 3470702848, 3594441415, 3717457704, 3839751791,
  3961323762, 4082173709, 4202301735, 4321707951, 4440392473, 4558355426, 4675596943, 4792117160, 4907916223, 5022994283,
  5137351495, 5250988020, 5363904024, 5476099678, 5587575154, 5698330632, 5808366293, 5917682326, 6026278933, 6134156318,
  6241314687, 6347754243, 6453475193, 6558477744, 6662762100, 6766328468, 6869177057, 6971308076, 7072721728, 7173418219,
  7273397749, 7372660517, 7471206715, 7569036536, 7666150168, 7762547794, 7858229590, 7953195731, 8047446385, 8140981714,
  8233801875, 8325907016, 8417297284, 8507972818, 8597933751, 8687180202, 8775712287, 8863530109, 8950633763, 9037023336,
  9122698900, 9207660519, 9291908244, 9375442115, 9458262160, 9540368394, 9621760816, 9702439415, 9782404165, 9861655024,
  9940191935, 10018014821, 10095123592, 10171518139, 10247198335, 10322164034, 10396415071, 10469951260, 10542772392, 10614878239,
  10686268549, 10756943047, 10826901433, 10896143382, 10964668542, 11032476531, 11099566943, 11165939339, 11231593251, 11296528180,
  11360743591, 11424238915, 11487013546, 11549066840, 11610398111, 11671006633, 11730891634, 11790052298, 11848487759, 11906197100,
  11963179350, 12019433481, 12074958403, 12129752963, 12183815938, 12237146034, 12289741874, 12341601999, 12392724859, 12443108802,
  12492752067, 12541652773, 12589808903, 12637218287, 12683878581, 12729787230, 12774946358, 12819358132, 12863024600, 12905947648,
  12948129210, 12989571181, 13030276140, 13070245305, 13109480503, 13147983523, 13185756117, 13222800000, 13259116849, 13294708305,
  13329575970, 13363721363, 13397146013, 13429851410, 13461839006, 13493110216, 13523666417, 13553508900, 13582638965, 13611057876,
  13638766856, 13665767091, 13692059678, 13717645725, 13742526301, 13766702436, 13790175121, 13812945306, 13835013901, 13856381777,
  13877049710, 13897018490, 13916288866, 13934861545, 13952737193, 13969916434, 13986400524, 14002191237, 14017288938, 14031694062,
  14045406885, 14058427640, 14070756632, 14082394002, 14093339845, 14103594942, 14113159286, 14122032828, 14130215468, 14137707056,
  14144507395, 14150616238, 14156033418, 14160758583, 14164791331, 14168131205, 14170777834, 14172730651, 14173989034, 14174552448,
  14174420156, 14173591804, 14172066680, 14169843862, 14166922363, 14163301134, 14158979061, 14153955124, 14148228072, 14141796586,
  14134659274, 14126814674, 14118261420, 14108997896, 14099022406, 14088333175, 14076928607, 14064806896, 14051965745, 14038403188,
  14024117068, 14009104964, 13993364669, 13976893530, 13959689188, 13941748730, 13923069428, 13903648353, 13883482439, 13862568522,
  13840903275, 13818483199, 13795304679, 13771363945, 13746657067, 13721179964, 13694928335, 13667897886, 13640083926, 13611481557,
  13582085660, 13551890881, 13520891613, 13489081986, 13456455842, 13423006719, 13388727824, 13353612100, 13317651991, 13280839523,
  13243166266, 13204623294, 13165201125, 13124889672, 13083678165, 13041555107, 12998508080, 12954523677, 12909587349, 12863683198,
  12816793738, 12768899528, 12719978724, 12670006414, 12618952904, 12567423745, 12515426861, 12462948871, 12409970792, 12356500565,
  12302535309, 12248165720, 12193217498, 12137770928, 12081822999, 12025370657, 11968410807, 11910940312, 11852955990, 11794454614,
  11735427009, 11675875763, 11615797507, 11555188825, 11494046250, 11432366261, 11370139096, 11307367328, 11244047275, 11180175213,
  11115747333, 11050753313, 10985195712, 10919070566, 10852373818, 10785101362, 10717249022, 10648812554, 10579787643, 10510162974,
  10439941020, 10369117242, 10297687024, 10225645664, 10152988380, 10079798080, 10006143141, 9931842223, 9856904941, 9781311015,
  9705054945, 9628146518, 9550564646, 9472303534, 9393452301, 9313909754, 9233669712, 9152725899, 9071071878, 8988701092,
  8905606865, 8821799494, 8737254817, 8651965712, 8565924862, 8479142822, 8391593914, 8303270346, 8214182827, 8124304419,
  8033684315, 7942275656, 7850050185, 7756998899, 7663112520, 7568381551, 7472817102, 7376388261, 7279084747, 7180896020,
  7081811200, 6981841597, 6880953198, 6779134147, 6676372254, 6572689263, 6468056022, 6362407149, 6255783193, 6148157680,
  6039493495, 5929816500, 5819066532, 5707279017, 5594379558, 5480389357, 5365279621, 5249029529, 5131623171, 5013036273,
  4893243357, 4772225527, 4649959148, 4526419719, 4401583518, 4275418234, 4147919829, 4019032973, 3888725837, 3756964862,
  3623714316, 3488936003, 3352590143, 3214633182, 3075019694, 2933700339, 2790633672, 2645747830, 2498981013, 2350266193,
  2199529849, 2046691290, 1891662092, 1734343693, 1574630533, 1412391517, 1247485681, 1079750920, 908997652, 735003354,
  557496366, 376144909, 190528518, 0]

private def c172_m0 : List Nat :=
[0, 118328142, 236068429, 353220723, 469784875, 585760722, 701148092, 815946799, 930156645, 1043777420,
  1156808899, 1269250845, 1381103007, 1492365119, 1603036900, 1713118054, 1822608270, 1931507219, 2039814556, 2147529918,
  2254652925, 2361183177, 2467120256, 2572463723, 2677213120, 2781367966, 2884927759, 2987891974, 3090260060, 3192031442,
  3293205518, 3393781660, 3493759211, 3593137483, 3691915758, 3790093285, 3887669279, 3984642917, 4081013338, 4176779641,
  4271940881, 4366496067, 4460444158, 4553784062, 4646514629, 4738634646, 4830142834, 4921037839, 5011318224, 5100982460,
  5190028910, 5278455810, 5366264527, 5453456410, 5540032791, 5625994984, 5711344642, 5796083569, 5880213008, 5963734184,
  6046648281, 6128956488, 6210659979, 6291759908, 6372257412, 6452153586, 6531449531, 6610146330, 6688245050, 6765746739,
  6842652401, 6918962996, 6994679519, 7069803001, 7144334346, 7218274414, 7291624156, 7364384478, 7436556294, 7508140640,
  7579138338, 7649550163, 7719376900, 7788619373, 7857278331, 7925354503, 7992848600, 8059761314, 8126093320, 8191845302,
  8257017926, 8321611810, 8385627551, 8449065759, 8511927025, 8574211981, 8635921179, 8697055057, 8757614096, 8817598759,
  8877010032, 8935847882, 8994112744, 9051805032, 9108925141, 9165473444, 9221450295, 9276856027, 9331690952, 9385955326,
  9439649421, 9492773486, 9545327748, 9597312414, 9648727669, 9699573640, 9749850469, 9799558274, 9848697151, 9897267175,
  9945268358, 9992700729, 10039564293, 10085859031, 10131584900, 10176741834, 10221329742, 10265348509, 10308797954, 10351677911,
  10393988190, 10435728575, 10476898823, 10517498665, 10557528315, 10596988385, 10635878427, 10674198053, 10711946758, 10749124009,
  10785729333, 10821762136, 10857221795, 10892108208, 10926420686, 10960158507, 10993320917, 11025907129, 11057916322, 11089347642,
  11120200299, 11150473367, 11180165884, 11209276852, 11237805338, 11265750267, 11293110524, 11319885063, 11346072688, 11371672494,
  11396683310, 11421103808, 11444932615, 11468168311, 11490809430, 11512854579, 11534302193, 11555150656, 11575398300, 11595043404,
  11614084322, 11632519221, 11650346208, 11667563330, 11684168774, 11700160565, 11715536361, 11730294069, 11744431454, 11757946078,
  11770835668, 11783097613, 11794729524, 11805728593, 11816092152, 11825817379, 11834901349, 11843341061, 11851133390, 11858275081,
  11864762787, 11870593044, 11875762265, 11880266745, 11884102613, 11887265997, 11889752725, 11891558464, 11892678710, 11893108779,
  11892843789, 11891878657, 11890208075, 11887826500, 11884728135, 11880906975, 11876356631, 11871070391, 11865041191, 11858261580,
  11850723679, 11842419140, 11833339088, 11823474084, 11812813978, 11801347858, 11789063926, 11775949346, 11761990054, 11747170476,
  11731473179, 11714878345, 11697362134, 11679461558, 11661174912, 11642500466, 11623436478, 11604042788, 11584346642, 11564253619,
  11543761916, 11522865444, 11501566628, 11479863609, 11457754507, 11435237421, 11412306044, 11388962827, 11365205810, 11341033010,
  11316442426, 11291427513, 11265981640, 11240111851, 11213825271, 11187101290, 11159933049, 11132337096, 11104306538, 11075843915,
  11046970917, 11017651768, 10987879324, 10957656076, 10926989453, 10895867249, 10864287034, 10832246339, 10799742687, 10766773559,
  10733341508, 10699443986, 10665073239, 10630226611, 10594906690, 10559110787, 10522846822, 10486101414, 10448855575, 10411117245,
  10372883540, 10334245152, 10295027778, 10255311701, 10215093907, 10174371339, 10133140900, 10091399448, 10049143798, 10006370720,
  9963071037, 9919247332, 9874896234, 9830014322, 9784598126, 9738644122, 9692142545, 9645095963, 9597500691, 9549353000,
  9500649078, 9451378598, 9401544116, 9351141663, 9300167180, 9248616554, 9196485605, 9143770086, 9090465675, 9036561054,
  8982058691, 8926954043, 8871242486, 8814919315, 8757979744, 8700506673, 8642568474, 8583983804, 8524762269, 8464883585,
  8404342245, 8343148030, 8281279846, 8218731893, 8155593281, 8091762811, 8027234295, 7962001449, 7896057830, 7829396873,
  7762011894, 7693913182, 7625076567, 7555494919, 7485160913, 7414085095, 7342241775, 7269623154, 7196239931, 7122065158,
  7047148017, 6971441639, 6894917757, 6817567355, 6739381143, 6660349612, 6580483860, 6499752963, 6418146626, 6335654294,
  6252265073, 6167990259, 6082795822, 5996669890, 5909600258, 5821608650, 5732665897, 5642706598, 5551771281, 5459833452,
  5366855976, 5272864688, 5177799405, 5081695526, 4984478629, 4886169888, 4786740482, 4686169558, 4584441174, 4481531022,
  4377413589, 4272069939, 4165476397, 4057608420, 3948442237, 3837945489, 3726114086, 3612892640, 3498249261, 3382150325,
  3264560026, 3145440092, 3024750658, 2902448076, 2778486818, 2652817432, 2525398346, 2396157557, 2265033107, 2131957789,
  1996857877, 1859652445, 1720252792, 1578560032, 1434468213, 1287845763, 1138551121, 986421416, 831266040, 672861039,
  510932605, 345145377, 175071727, 0]

private def c172_out : List Nat :=
[0, 118328105, 236068355, 353220612, 469784727, 585760538, 701147872, 815946543, 930156354, 1043777094,
  1156808538, 1269250450, 1381102578, 1492364656, 1603036404, 1713117525, 1822607708, 1931506624, 2039813929, 2147529259,
  2254652234, 2361182455, 2467119503, 2572462940, 2677212307, 2781367123, 2884926887, 2987891072, 3090259128, 3192030481,
  3293204529, 3393780643, 3493758166, 3593136410, 3691914658, 3790092158, 3887668125, 3984641736, 4081012131, 4176778408,
  4271939622, 4366494782, 4460442848, 4553782728, 4646513270, 4738633263, 4830141427, 4921036408, 5011316770, 5100980983,
  5190027411, 5278454289, 5366262984, 5453454845, 5540031205, 5625993377, 5711343015, 5796081921, 5880211340, 5963732496,
  6046646573, 6128954761, 6210658233, 6291758144, 6372255630, 6452151786, 6531447713, 6610144495, 6688243198, 6765744870,
  6842650516, 6918961095, 6994677602, 7069801068, 7144332398, 7218272451, 7291622179, 7364382486, 7436554288, 7508138620,
  7579136304, 7649548115, 7719374839, 7788617299, 7857276244, 7925352403, 7992846487, 8059759189, 8126091183, 8191843154,
  8257015767, 8321609640, 8385625370, 8449063568, 8511924823, 8574209769, 8635918957, 8697052825, 8757611855, 8817596509,
  8877007773, 8935845615, 8994110469, 9051802749, 9108922850, 9165471146, 9221447990, 9276853714, 9331688632, 9385953000,
  9439647088, 9492771146, 9545325402, 9597310062, 9648725312, 9699571278, 9749848101, 9799555900, 9848694772, 9897264791,
  9945265970, 9992698337, 10039561897, 10085856631, 10131582497, 10176739428, 10221327333, 10265346097, 10308795539, 10351675494,
  10393985771, 10435726153, 10476896399, 10517496239, 10557525887, 10596985955, 10635875995, 10674195619, 10711944323, 10749121573,
  10785726896, 10821759699, 10857219358, 10892105771, 10926418249, 10960156070, 10993318480, 11025904693, 11057913887, 11089345208,
  11120197866, 11150470936, 11180163455, 11209274424, 11237802912, 11265747843, 11293108102, 11319882644, 11346070271, 11371670080,
  11396680899, 11421101400, 11444930210, 11468165910, 11490807033, 11512852186, 11534299803, 11555148270, 11575395918, 11595041026,
  11614081949, 11632516852, 11650343843, 11667560970, 11684166419, 11700158215, 11715534017, 11730291731, 11744429122, 11757943752,
  11770833348, 11783095299, 11794727217, 11805726293, 11816089858, 11825815092, 11834899069, 11843338788, 11851131125, 11858272823,
  11864760537, 11870590802, 11875760031, 11880264519, 11884100395, 11887263787, 11889750523, 11891556270, 11892676525, 11893106602,
  11892841621, 11891876498, 11890205925, 11887824359, 11884726004, 11880904854, 11876354520, 11871068290, 11865039100, 11858259499,
  11850721608, 11842417079, 11833337037, 11823472043, 11812811948, 11801345838, 11789061917, 11775947348, 11761988067, 11747168500,
  11731471214, 11714876391, 11697360191, 11679459626, 11661172992, 11642498557, 11623434581, 11604040903, 11584344769, 11564251757,
  11543760065, 11522863605, 11501564801, 11479861794, 11457752703, 11435235629, 11412304263, 11388961057, 11365204051, 11341031262,
  11316440689, 11291425787, 11265979926, 11240110148, 11213823580, 11187099611, 11159931382, 11132335440, 11104304894, 11075842282,
  11046969295, 11017650157, 10987877724, 10957654488, 10926987876, 10895865683, 10864285479, 10832244796, 10799741156, 10766772039,
  10733339999, 10699442488, 10665071752, 10630225135, 10594905225, 10559109333, 10522845380, 10486099983, 10448854156, 10411115837,
  10372882143, 10334243766, 10295026403, 10255310338, 10215092555, 10174369999, 10133139571, 10091398130, 10049142491, 10006369425,
  9963069753, 9919246060, 9874894974, 9830013074, 9784596889, 9738642897, 9692141331, 9645094760, 9597499499, 9549351819,
  9500647908, 9451377439, 9401542968, 9351140527, 9300166055, 9248615440, 9196484503, 9143768995, 9090464596, 9036559986,
  8982057635, 8926952999, 8871241454, 8814918295, 8757978735, 8700505675, 8642567488, 8583982829, 8524761306, 8464882633,
  8404341304, 8343147100, 8281278927, 8218730985, 8155592384, 8091761925, 8027233420, 7962000586, 7896056978, 7829396033,
  7762011065, 7693912365, 7625075762, 7555494125, 7485160130, 7414084323, 7342241015, 7269622406, 7196239194, 7122064432,
  7047147303, 6971440936, 6894917066, 6817566675, 6739380474, 6660348955, 6580483215, 6499752330, 6418146005, 6335653685,
  6252264475, 6167989672, 6082795246, 5996669325, 5909599704, 5821608107, 5732665365, 5642706077, 5551770771, 5459832954,
  5366855489, 5272864213, 5177798941, 5081695073, 4984478188, 4886169458, 4786740064, 4686169151, 4584440778, 4481530637,
  4377413215, 4272069576, 4165476045, 4057608079, 3948441908, 3837945171, 3726113779, 3612892344, 3498248977, 3382150052,
  3264559765, 3145439842, 3024750419, 2902447848, 2778486601, 2652817227, 2525398153, 2396157375, 2265032937, 2131957631,
  1996857731, 1859652311, 1720252670, 1578559921, 1434468113, 1287845675, 1138551044, 986421350, 831265985, 672860995,
  510932572, 345145355, 175071716, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 393 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 263 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 73821411 74393670 1000000 tailC_130_1024 263 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 153665636874 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    153665636874 * 572259 ^ 40 ≤ 31 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 31 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 393, (runPrimalTours 393 130 1024 40 (gsInitList180 393)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 393) (b := 130) (epsP := 1024) (s_sub_b := 263) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 73821411) (bp := 74393670) (p := 572259) (q := 1000000)
    (D := 1000000000) (A := 153665636874) (B := 31) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 393 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 221) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 393 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 221) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 393 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 393 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 393 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 393 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 393 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 393 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 393 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 393 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 118328103 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 393 W14_D_FIN W14_EPS_172 (runCone 393 w14OuterCone c172_out) = 118328103 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 118328103 D24 (34003120 * 34003120) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 393 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 393 393 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 393 393 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 393, (gsSchedUQ24_180 393 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 393 w14OuterStages = (runPrimalTours 393 172 W14_EPS_172 17 (runPrimalTours 393 130 W14_EPS_PRE 40 (gsInitList180 393))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 393 w14OuterStages = (runPrimalTours 393 172 44000 17 (runPrimalTours 393 130 1024 40 (gsInitList180 393))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 393 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 393) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 393) (le_refl 393)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 393) (le_refl 393)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 118328103 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 393 W14_D_FIN W14_EPS_172
            (runCone 393 w14OuterCone (gsSchedUQ24_180 393 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 393 W14_D_FIN W14_EPS_172 (runCone 393 w14OuterCone c172_out) := hmono_n
      _ = 118328103 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((118328103 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((34003120 * 34003120 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
