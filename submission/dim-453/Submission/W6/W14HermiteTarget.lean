import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 453` Hermite Multiplier (`gamma = 568467 / 10000 = 56.846700`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x26` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `135571895` (`gamma_exact = 56.846652 <= 56.846700`).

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
def W14_GAMMA_NUM : Nat := 568467
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 26 W14_EPS_172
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
[0, 1141701376, 2278350976, 3409948800, 4536494848, 5657989120, 6774431616, 7885822336, 8992161280, 10093448448,
  11189683840, 12280867456, 13366999296, 14448079360, 15524107648, 16595084160, 17661008896, 18721881856, 19777703040, 20828472448,
  21874190080, 22914855936, 23950470016, 24981032320, 26006542848, 27027001600, 28042408576, 29052763776, 30058067200, 31058318848,
  32053518720, 33043666816, 34028763136, 35008807680, 35983800448, 36953741440, 37918630656, 38878468096, 39833253760, 40782987648,
  41727669760, 42667300096, 43601878656, 44531405440, 45455880448, 46375303680, 47289675136, 48198994816, 49103262720, 50002478848,
  50896643200, 51785755776, 52669816576, 53548825600, 54422782848, 55291688320, 56155542016, 57014343936, 57868094080, 58716792448,
  59560439040, 60399033856, 61232576896, 62061068160, 62884507648, 63702895360, 64516231296, 65324515456, 66127747840, 66925928448,
  67719057280, 68507134336, 69290159616, 70068133120, 70841054848, 71608924800, 72371742976, 73129509376, 73882224000, 74629886848,
  75372497920, 76110057216, 76842564736, 77570020480, 78292424448, 79009776640, 79722077056, 80429325696, 81131522560, 81828667648,
  82520760960, 83207802496, 83889792256, 84566730240, 85238616448, 85905450880, 86567233536, 87223964416, 87875643520, 88522270848,
  89163846400, 89800370176, 90431842176, 91058262400, 91679630848, 92295947520, 92907212416, 93513425536, 94114586880, 94710696448,
  95301754240, 95887760256, 96468714496, 97044616960, 97615467648, 98181266560, 98742013696, 99297709056, 99848352640, 100393944448,
  100934484480, 101469972736, 102000409216, 102525793920, 103046126848, 103561408000, 104071637376, 104576814976, 105076940800, 105572014848,
  106062037120, 106547007616, 107026926336, 107501793280, 107971608448, 108436371840, 108896083456, 109350743296, 109800351360, 110244907648,
  110684412160, 111118864896, 111548265856, 111972615040, 112391912448, 112806158080, 113215351936, 113619494016, 114018584320, 114412622848,
  114801609600, 115185544576, 115564427776, 115938259200, 116307038848, 116670766720, 117029442816, 117383067136, 117731639680, 118075160448,
  118413629440, 118747046656, 119075412096, 119398725760, 119716987648, 120030197760, 120338356096, 120641462656, 120939517440, 121232520448,
  121520471680, 121803371136, 122081218816, 122354014720, 122621758848, 122884451200, 123142091776, 123394680576, 123642217600, 123884702848,
  124122136320, 124354518016, 124581847936, 124804126080, 125021352448, 125233527040, 125440649856, 125642720896, 125839740160, 126031707648,
  126218623360, 126400487296, 126577299456, 126749059840, 126915768448, 127077425280, 127234030336, 127385583616, 127532085120, 127673534848,
  127809932800, 127941278976, 128067573376, 128188816000, 128305006848, 128416145920, 128522233216, 128623268736, 128719252480, 128810184448,
  128896064640, 128976893056, 129052669696, 129123394560, 129189067648, 129249688960, 129305258496, 129355776256, 129401242240, 129441656448,
  129477018880, 129507329536, 129532588416, 129552795520, 129567950848, 129578054400, 129583106176, 129583106176, 129578054400, 129567950848,
  129552795520, 129532588416, 129507329536, 129477018880, 129441656448, 129401242240, 129355776256, 129305258496, 129249688960, 129189067648,
  129123394560, 129052669696, 128976893056, 128896064640, 128810184448, 128719252480, 128623268736, 128522233216, 128416145920, 128305006848,
  128188816000, 128067573376, 127941278976, 127809932800, 127673534848, 127532085120, 127385583616, 127234030336, 127077425280, 126915768448,
  126749059840, 126577299456, 126400487296, 126218623360, 126031707648, 125839740160, 125642720896, 125440649856, 125233527040, 125021352448,
  124804126080, 124581847936, 124354518016, 124122136320, 123884702848, 123642217600, 123394680576, 123142091776, 122884451200, 122621758848,
  122354014720, 122081218816, 121803371136, 121520471680, 121232520448, 120939517440, 120641462656, 120338356096, 120030197760, 119716987648,
  119398725760, 119075412096, 118747046656, 118413629440, 118075160448, 117731639680, 117383067136, 117029442816, 116670766720, 116307038848,
  115938259200, 115564427776, 115185544576, 114801609600, 114412622848, 114018584320, 113619494016, 113215351936, 112806158080, 112391912448,
  111972615040, 111548265856, 111118864896, 110684412160, 110244907648, 109800351360, 109350743296, 108896083456, 108436371840, 107971608448,
  107501793280, 107026926336, 106547007616, 106062037120, 105572014848, 105076940800, 104576814976, 104071637376, 103561408000, 103046126848,
  102525793920, 102000409216, 101469972736, 100934484480, 100393944448, 99848352640, 99297709056, 98742013696, 98181266560, 97615467648,
  97044616960, 96468714496, 95887760256, 95301754240, 94710696448, 94114586880, 93513425536, 92907212416, 92295947520, 91679630848,
  91058262400, 90431842176, 89800370176, 89163846400, 88522270848, 87875643520, 87223964416, 86567233536, 85905450880, 85238616448,
  84566730240, 83889792256, 83207802496, 82520760960, 81828667648, 81131522560, 80429325696, 79722077056, 79009776640, 78292424448,
  77570020480, 76842564736, 76110057216, 75372497920, 74629886848, 73882224000, 73129509376, 72371742976, 71608924800, 70841054848,
  70068133120, 69290159616, 68507134336, 67719057280, 66925928448, 66127747840, 65324515456, 64516231296, 63702895360, 62884507648,
  62061068160, 61232576896, 60399033856, 59560439040, 58716792448, 57868094080, 57014343936, 56155542016, 55291688320, 54422782848,
  53548825600, 52669816576, 51785755776, 50896643200, 50002478848, 49103262720, 48198994816, 47289675136, 46375303680, 45455880448,
  44531405440, 43601878656, 42667300096, 41727669760, 40782987648, 39833253760, 38878468096, 37918630656, 36953741440, 35983800448,
  35008807680, 34028763136, 33043666816, 32053518720, 31058318848, 30058067200, 29052763776, 28042408576, 27027001600, 26006542848,
  24981032320, 23950470016, 22914855936, 21874190080, 20828472448, 19777703040, 18721881856, 17661008896, 16595084160, 15524107648,
  14448079360, 13366999296, 12280867456, 11189683840, 10093448448, 8992161280, 7885822336, 6774431616, 5657989120, 4536494848,
  3409948800, 2278350976, 1141701376, 0]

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
[0, 163856653, 326993843, 489411605, 651109976, 812088992, 972348691, 1131889111, 1290710290, 1448812268,
  1606195083, 1762858776, 1918803386, 2074028953, 2228535517, 2382323118, 2535391796, 2687741590, 2839372539, 2990284681,
  3140478054, 3289952695, 3438708640, 3586745925, 3734064584, 3880664649, 4026546153, 4171709125, 4316153593, 4459879584,
  4602887123, 4745176232, 4886746931, 5027599237, 5167733166, 5307148730, 5445845938, 5583824797, 5721085308, 5857627471,
  5993451281, 6128556729, 6262943801, 6396612480, 6529562743, 6661794563, 6793307906, 6924102733, 7054179000, 7183536656,
  7312175643, 7440095896, 7567297342, 7693779902, 7819543488, 7944588002, 8068913339, 8192519382, 8315406005, 8437573071,
  8559020431, 8679747923, 8799755373, 8919042592, 9037609377, 9155455507, 9272580743, 9388984865, 9504667672, 9619628979,
  9733868617, 9847386434, 9960182293, 10072256078, 10183607684, 10294237020, 10404144010, 10513328592, 10621790717, 10729530350,
  10836547469, 10942842063, 11048414135, 11153263699, 11257390779, 11360795412, 11463477644, 11565437532, 11666675143, 11767190552,
  11866983844, 11966055113, 12064404461, 12162031998, 12258937842, 12355122117, 12450584955, 12545326494, 12639346879, 12732646261,
  12825224795, 12917082642, 13008219968, 13098636943, 13188333741, 13277310541, 13365567524, 13453104879, 13539922809, 13626021516,
  13711401206, 13796062084, 13880004356, 13963228228, 14045733906, 14127521596, 14208591507, 14288943847, 14368578821, 14447496634,
  14525697486, 14603181575, 14679949095, 14756000238, 14831335192, 14905954139, 14979857257, 15053044720, 15125516696, 15197273347,
  15268314829, 15338641292, 15408252882, 15477149738, 15545331992, 15612799765, 15679553172, 15745592316, 15810917293, 15875528187,
  15939425073, 16002608014, 16065077061, 16126832254, 16187873621, 16248201176, 16307814920, 16366714841, 16424900913, 16482373094,
  16539131326, 16595175534, 16650505627, 16705121496, 16759023014, 16812210035, 16864682394, 16916439904, 16967482358, 17017809527,
  17067421160, 17116316981, 17164496689, 17211959960, 17258706441, 17304735752, 17350047486, 17394641204, 17438516439, 17481672690,
  17524109423, 17565826069, 17606822022, 17647096637, 17686649230, 17725479074, 17763585397, 17800967383, 17837624166, 17873554829,
  17908758401, 17943233854, 17976980098, 18009995980, 18042280277, 18073831694, 18104648856, 18134730303, 18164074485, 18192679750,
  18220544337, 18247666365, 18274043817, 18299674523, 18324556139, 18348686110, 18372066560, 18394699656, 18416587446, 18437731816,
  18458134700, 18477797993, 18496724274, 18514914761, 18532371281, 18549095623, 18565089539, 18580354744, 18594892915, 18608705693,
  18621794680, 18634161395, 18645807367, 18656734086, 18666943004, 18676435536, 18685213059, 18693276864, 18700628252, 18707268485,
  18713198787, 18718420344, 18722934253, 18726741622, 18729843520, 18732240977, 18733934984, 18734926491, 18735216408, 18734805606,
  18733694861, 18731884963, 18729376661, 18726170662, 18722267632, 18717668195, 18712373607, 18706385642, 18699704665, 18692331111,
  18684265256, 18675507333, 18666057647, 18655916339, 18645083504, 18633559923, 18621345590, 18608440455, 18594844417, 18580557328,
  18565578990, 18549909155, 18533547657, 18516494144, 18498748214, 18480309410, 18461177361, 18441351500, 18420831205, 18399615942,
  18377704972, 18355097942, 18331794141, 18307792645, 18283092468, 18257692561, 18231591810, 18204789195, 18177283465, 18149073301,
  18120157312, 18090534034, 18060202102, 18029159900, 17997405732, 17964937823, 17931754577, 17897854188, 17863234359, 17827893124,
  17791828327, 17755037545, 17717518572, 17679268755, 17640285735, 17600566599, 17560108619, 17518908866, 17476964275, 17434271680,
  17390827755, 17346629001, 17301671803, 17255952391, 17209466835, 17162211054, 17114180748, 17065371621, 17015778983, 16965397936,
  16914223361, 16862249904, 16809471958, 16755883654, 16701478832, 16646251031, 16590193459, 16533299058, 16475560271, 16416969125,
  16357517191, 16297195541, 16235994695, 16173904564, 16110914379, 16047012643, 15982186938, 15916423858, 15849708852, 15782026023,
  15713357885, 15643684997, 15572985515, 15501234528, 15428402340, 15355094503, 15281318941, 15207062273, 15132305516, 15057056611,
  14981312678, 14905164411, 14828437511, 14751212263, 14673485656, 14595254636, 14516516109, 14437266936, 14357503936, 14277223882,
  14196417600, 14115087676, 14033230743, 13950843383, 13867922130, 13784463463, 13700457621, 13615907175, 13530808445, 13445157705,
  13358951147, 13272178449, 13184842170, 13096938346, 13008462921, 12919411787, 12829780769, 12739565623, 12648762034, 12557358687,
  12465358055, 12372755600, 12279546704, 12185726666, 12091290705, 11996321727, 11900888110, 11804808515, 11708092555, 11610719951,
  11512685203, 11413998098, 11314637548, 11214597759, 11113967848, 11012646623, 10910627903, 10807905412, 10704472713, 10600323250,
  10495450345, 10389864296, 10283540941, 10176473158, 10068653631, 9960092914, 9850765328, 9740663082, 9629796885, 9518139799,
  9405741017, 9292553680, 9178549532, 9063719568, 8948054511, 8831544864, 8714201737, 8595994218, 8476912027, 8356944622,
  8236081124, 8114332843, 7991665766, 7868068037, 7743527467, 7618065798, 7491653879, 7364226328, 7235823694, 7106419503,
  6975976641, 6844520968, 6711992323, 6578426130, 6443747993, 6307979114, 6171090701, 6033061931, 5893876895, 5753511319,
  5611939725, 5469143217, 5325098160, 5179780054, 5033165175, 4885221213, 4735944130, 4585278596, 4433192782, 4279653130,
  4124623906, 3968066915, 3809942377, 3650206738, 3488814572, 3325716540, 3160871195, 2994206675, 2825661180, 2655167682,
  2482652660, 2308035424, 2131227548, 1952130471, 1770638633, 1586620939, 1399936425, 1210422987, 1017891041, 822118065,
  622832399, 419702264, 212307195, 0]

private def eVec130 : List Nat :=
[0, 10721499, 21396142, 32023579, 42603466, 53135462, 63619230, 74054438, 84440755, 94777858,
  105065424, 115303137, 125490684, 135627755, 145714044, 155749250, 165733075, 175665225, 185545409, 195373342,
  205148741, 214871327, 224540825, 234156964, 243719476, 253228098, 262682569, 272082634, 281428039, 290718536,
  299953879, 309133827, 318258142, 327326588, 336338936, 345294959, 354194432, 363037135, 371822852, 380551369,
  389222478, 397835971, 406391647, 414889306, 423328753, 431709794, 440032242, 448295910, 456500616, 464646182,
  472732431, 480759193, 488726296, 496633577, 504480872, 512268022, 519994872, 527661268, 535267061, 542812104,
  550296254, 557719371, 565081317, 572381960, 579621166, 586798810, 593914765, 600968913, 607961139, 614891336,
  621759400, 628565233, 635308742, 641989840, 648608445, 655164479, 661657869, 668088547, 674456450, 680761521,
  687003704, 693182951, 699299217, 705352461, 711342649, 717269746, 723133728, 728934569, 734672250, 740346757,
  745958079, 751506207, 756991138, 762412873, 767771416, 773066773, 778298958, 783467984, 788573870, 793616637,
  798596312, 803512922, 808366500, 813157080, 817884702, 822549405, 827151236, 831690241, 836166471, 840579980,
  844930824, 849219062, 853444757, 857607973, 861708777, 865747240, 869723434, 873637436, 877489322, 881279173,
  885007072, 888673104, 892277356, 895819919, 899300885, 902720348, 906078403, 909375152, 912610693, 915785130,
  918898568, 921951113, 924942875, 927873965, 930744495, 933554580, 936304335, 938993881, 941623335, 944192821,
  946702460, 949152379, 951542704, 953873563, 956145086, 958357404, 960510649, 962604957, 964640462, 966617303,
  968535616, 970395542, 972197223, 973940799, 975626416, 977254217, 978824350, 980336960, 981792197, 983190210,
  984531150, 985815168, 987042416, 988213050, 989327222, 990385090, 991386809, 992332538, 993222434, 994056657,
  994835367, 995558726, 996226894, 996840035, 997398312, 997901888, 998350930, 998745602, 999086071, 999372503,
  999605066, 999783928, 999909259, 999981226, 1000000000, 999965752, 999878652, 999738872, 999546583, 999301959,
  999005172, 998656395, 998255803, 997803568, 997299867, 996744873, 996138981, 995482583, 994776067, 994019818,
  993214221, 992359653, 991456491, 990505110, 989505880, 988459170, 987365344, 986224766, 985037794, 983804785,
  982526094, 981202073, 979833069, 978419429, 976961496, 975459611, 973914112, 972325334, 970693611, 969019272,
  967302646, 965544058, 963743830, 961902283, 960019735, 958096501, 956132894, 954129225, 952085802, 950002930,
  947880914, 945720054, 943520648, 941282994, 939007386, 936694116, 934343473, 931955744, 929531216, 927070171,
  924572891, 922039653, 919470734, 916866410, 914226951, 911552630, 908843713, 906100466, 903323155, 900512041,
  897667383, 894789441, 891878469, 888934723, 885958454, 882949912, 879909346, 876837001, 873733124, 870597955,
  867431736, 864234705, 861007100, 857749156, 854461105, 851143181, 847795612, 844418626, 841012450, 837577309,
  834113425, 830621019, 827100311, 823551518, 819974856, 816370540, 812738783, 809079796, 805393787, 801680965,
  797941537, 794175706, 790383676, 786565649, 782721824, 778852400, 774957574, 771037541, 767092495, 763122629,
  759128133, 755109197, 751066008, 746998755, 742907621, 738792790, 734654444, 730492765, 726307932, 722100123,
  717869515, 713616283, 709340601, 705042642, 700722577, 696380576, 692016809, 687631442, 683224641, 678796572,
  674347398, 669877281, 665386383, 660874863, 656342881, 651790592, 647218154, 642625722, 638013449, 633381489,
  628729991, 624059108, 619368987, 614659777, 609931625, 605203473, 600475321, 595747169, 591019017, 586290865,
  581562713, 576834561, 572106409, 567378257, 562650105, 557921953, 553193801, 548465649, 543737497, 539009345,
  534281193, 529553041, 524824889, 520096737, 515368585, 510640433, 505912281, 501184129, 496455977, 491727825,
  486999673, 482271521, 477543369, 472815217, 468087065, 463358913, 458630761, 453902609, 449174457, 444446305,
  439718153, 434990001, 430261849, 425533697, 420805545, 416077393, 411349241, 406621089, 401892937, 397164785,
  392436633, 387708481, 382980329, 378252177, 373524025, 368795873, 364067721, 359339569, 354611417, 349883265,
  345155113, 340426961, 335698809, 330970657, 326242505, 321514353, 316786201, 312058049, 307329897, 302601745,
  297873593, 293145441, 288417289, 283689137, 278960985, 274232833, 269504681, 264776529, 260048377, 255320225,
  250592073, 245863921, 241135769, 236407617, 231679465, 226951313, 222223161, 217495009, 212766857, 208038705,
  203310553, 198582401, 193854249, 189126097, 184397945, 179669793, 174941641, 170213489, 165485337, 160757185,
  156029033, 151300881, 146572729, 141844577, 137116425, 132388273, 127660121, 122931969, 118203817, 113475665,
  108747513, 104019361, 99291209, 94563057, 89834905, 85106753, 80378601, 75650448, 70922295, 66194142,
  61465989, 56737836, 52009683, 47281530, 42553377, 37825224, 33097071, 28368918, 23640765, 18912612,
  14184459, 9456306, 4728153, 0]

private def u130 : List Nat :=
[0, 163856654, 326993844, 489411606, 651109977, 812088993, 972348692, 1131889112, 1290710291, 1448812269,
  1606195084, 1762858777, 1918803387, 2074028954, 2228535518, 2382323119, 2535391797, 2687741591, 2839372540, 2990284682,
  3140478055, 3289952696, 3438708641, 3586745926, 3734064585, 3880664650, 4026546154, 4171709126, 4316153594, 4459879585,
  4602887124, 4745176233, 4886746932, 5027599238, 5167733168, 5307148732, 5445845940, 5583824799, 5721085310, 5857627473,
  5993451283, 6128556731, 6262943803, 6396612482, 6529562745, 6661794565, 6793307908, 6924102735, 7054179002, 7183536658,
  7312175645, 7440095898, 7567297344, 7693779904, 7819543490, 7944588004, 8068913341, 8192519384, 8315406007, 8437573073,
  8559020433, 8679747925, 8799755375, 8919042594, 9037609379, 9155455509, 9272580745, 9388984867, 9504667674, 9619628981,
  9733868619, 9847386436, 9960182295, 10072256080, 10183607686, 10294237022, 10404144012, 10513328595, 10621790720, 10729530353,
  10836547472, 10942842066, 11048414138, 11153263702, 11257390782, 11360795415, 11463477647, 11565437535, 11666675146, 11767190555,
  11866983847, 11966055116, 12064404464, 12162032001, 12258937845, 12355122120, 12450584958, 12545326497, 12639346882, 12732646264,
  12825224798, 12917082645, 13008219971, 13098636946, 13188333744, 13277310544, 13365567527, 13453104882, 13539922812, 13626021519,
  13711401209, 13796062087, 13880004359, 13963228231, 14045733909, 14127521599, 14208591510, 14288943850, 14368578824, 14447496637,
  14525697489, 14603181578, 14679949098, 14756000241, 14831335195, 14905954142, 14979857260, 15053044723, 15125516699, 15197273350,
  15268314832, 15338641295, 15408252885, 15477149741, 15545331995, 15612799768, 15679553175, 15745592319, 15810917296, 15875528190,
  15939425076, 16002608017, 16065077064, 16126832257, 16187873624, 16248201179, 16307814923, 16366714844, 16424900916, 16482373097,
  16539131329, 16595175537, 16650505630, 16705121499, 16759023017, 16812210038, 16864682397, 16916439907, 16967482361, 17017809530,
  17067421163, 17116316984, 17164496692, 17211959963, 17258706444, 17304735755, 17350047489, 17394641207, 17438516442, 17481672693,
  17524109426, 17565826072, 17606822025, 17647096640, 17686649233, 17725479077, 17763585400, 17800967386, 17837624169, 17873554832,
  17908758404, 17943233857, 17976980101, 18009995983, 18042280280, 18073831697, 18104648859, 18134730306, 18164074488, 18192679753,
  18220544340, 18247666368, 18274043820, 18299674526, 18324556142, 18348686113, 18372066563, 18394699659, 18416587449, 18437731819,
  18458134703, 18477797996, 18496724277, 18514914764, 18532371284, 18549095626, 18565089542, 18580354747, 18594892918, 18608705696,
  18621794683, 18634161398, 18645807370, 18656734089, 18666943007, 18676435539, 18685213062, 18693276867, 18700628255, 18707268488,
  18713198790, 18718420347, 18722934256, 18726741625, 18729843523, 18732240980, 18733934987, 18734926494, 18735216411, 18734805609,
  18733694864, 18731884966, 18729376664, 18726170665, 18722267635, 18717668198, 18712373610, 18706385645, 18699704668, 18692331114,
  18684265259, 18675507336, 18666057650, 18655916342, 18645083507, 18633559926, 18621345593, 18608440458, 18594844420, 18580557331,
  18565578993, 18549909158, 18533547660, 18516494147, 18498748217, 18480309413, 18461177364, 18441351503, 18420831208, 18399615945,
  18377704975, 18355097945, 18331794144, 18307792648, 18283092471, 18257692564, 18231591813, 18204789198, 18177283468, 18149073304,
  18120157315, 18090534037, 18060202105, 18029159903, 17997405735, 17964937826, 17931754580, 17897854191, 17863234362, 17827893127,
  17791828330, 17755037548, 17717518575, 17679268758, 17640285738, 17600566602, 17560108622, 17518908869, 17476964278, 17434271683,
  17390827758, 17346629004, 17301671806, 17255952394, 17209466838, 17162211057, 17114180751, 17065371624, 17015778986, 16965397939,
  16914223364, 16862249907, 16809471961, 16755883657, 16701478835, 16646251034, 16590193462, 16533299061, 16475560274, 16416969128,
  16357517194, 16297195544, 16235994697, 16173904566, 16110914381, 16047012645, 15982186940, 15916423860, 15849708854, 15782026025,
  15713357887, 15643684999, 15572985517, 15501234530, 15428402342, 15355094505, 15281318943, 15207062275, 15132305518, 15057056613,
  14981312680, 14905164413, 14828437513, 14751212265, 14673485658, 14595254638, 14516516111, 14437266938, 14357503938, 14277223884,
  14196417602, 14115087678, 14033230745, 13950843385, 13867922132, 13784463465, 13700457623, 13615907177, 13530808447, 13445157707,
  13358951149, 13272178451, 13184842172, 13096938348, 13008462923, 12919411789, 12829780771, 12739565625, 12648762036, 12557358689,
  12465358057, 12372755602, 12279546706, 12185726668, 12091290707, 11996321729, 11900888112, 11804808517, 11708092557, 11610719953,
  11512685205, 11413998100, 11314637550, 11214597761, 11113967850, 11012646625, 10910627905, 10807905414, 10704472715, 10600323252,
  10495450347, 10389864298, 10283540943, 10176473159, 10068653632, 9960092915, 9850765329, 9740663083, 9629796886, 9518139800,
  9405741018, 9292553681, 9178549533, 9063719569, 8948054512, 8831544865, 8714201738, 8595994219, 8476912028, 8356944623,
  8236081125, 8114332844, 7991665767, 7868068038, 7743527468, 7618065799, 7491653880, 7364226329, 7235823695, 7106419504,
  6975976642, 6844520969, 6711992324, 6578426131, 6443747994, 6307979115, 6171090702, 6033061932, 5893876896, 5753511320,
  5611939726, 5469143218, 5325098161, 5179780055, 5033165176, 4885221214, 4735944131, 4585278597, 4433192783, 4279653131,
  4124623907, 3968066916, 3809942378, 3650206739, 3488814573, 3325716541, 3160871196, 2994206676, 2825661181, 2655167683,
  2482652661, 2308035425, 2131227549, 1952130472, 1770638634, 1586620940, 1399936426, 1210422988, 1017891042, 822118066,
  622832400, 419702265, 212307196, 0]

private def c172_m0 : List Nat :=
[0, 135573347, 270555794, 404947466, 538748488, 671958985, 804579081, 936608902, 1068048572, 1198898214,
  1329157952, 1458827909, 1587908206, 1716398965, 1844300304, 1971612343, 2098335198, 2224468985, 2350013818, 2474969809,
  2599337067, 2723115701, 2846305817, 2968907521, 3090920923, 3212346128, 3333183241, 3453432360, 3573093582, 3692167000,
  3810652703, 3928550775, 4045861300, 4162584356, 4278720019, 4394268357, 4509229436, 4623603315, 4737390048, 4850589684,
  4963202267, 5075227835, 5186666420, 5297518047, 5407782736, 5517460501, 5626551348, 5735055277, 5842972283, 5950302354,
  6057045471, 6163201605, 6268770721, 6373752775, 6478147715, 6581955481, 6685176002, 6787809200, 6889854986, 6991313263,
  7092183923, 7192466848, 7292161909, 7391268968, 7489787875, 7587718469, 7685060576, 7781814012, 7877978578, 7973554064,
  8068540245, 8162936885, 8256743732, 8349960520, 8442586968, 8534622780, 8626067645, 8716921234, 8807183202, 8896853186,
  8985930806, 9074415663, 9162307337, 9249605391, 9336309366, 9422418781, 9507933134, 9592851900, 9677174528, 9760900443,
  9844029044, 9926559702, 10008491760, 10089824530, 10170557295, 10250689303, 10330219769, 10409147870, 10487472746, 10565193495,
  10642309172, 10718818786, 10794721297, 10870015612, 10944700581, 11018774992, 11092237565, 11165086946, 11237321699, 11308940294,
  11379941095, 11450322337, 11520085387, 11589231595, 11657762292, 11725678793, 11792982751, 11859675969, 11925759691, 11991235142,
  12056103505, 12120365971, 12184023712, 12247077884, 12309529623, 12371380023, 12432630186, 12493281196, 12553334119, 12612790004,
  12671649854, 12729914629, 12787585324, 12844662970, 12901148472, 12957042690, 13012346575, 13067061032, 13121186976, 13174725443,
  13227677254, 13280043185, 13331824021, 13383020586, 13433633628, 13483663877, 13533112044, 13581978822, 13630264884, 13677970916,
  13725097583, 13771645503, 13817615273, 13863007504, 13907822785, 13952061750, 13995724950, 14038812824, 14081325853, 14123264499,
  14164629748, 14205421568, 14245640394, 14285286640, 14324360700, 14362862948, 14400793738, 14438153402, 14474942253, 14511160547,
  14546808556, 14581886528, 14616394692, 14650333254, 14683702399, 14716502254, 14748732961, 14780394638, 14811487381, 14842011265,
  14871966303, 14901352523, 14930169930, 14958418506, 14986098208, 15013208969, 15039750698, 15065723280, 15091126535, 15115960297,
  15140224375, 15163918553, 15187042589, 15209596214, 15231579642, 15252993484, 15273837293, 15294110681, 15313813143, 15332944146,
  15351503216, 15369489761, 15386903157, 15403743302, 15420009506, 15435701048, 15450817174, 15465357097, 15479319997, 15492705019,
  15505511373, 15517738133, 15529384338, 15540448988, 15550931152, 15560829754, 15570143680, 15578871883, 15587013167, 15594566628,
  15601531095, 15607905239, 15613687687, 15618877020, 15623471771, 15627470548, 15630871785, 15633673867, 15635875126, 15637473840,
  15638468364, 15638856864, 15638637448, 15637808164, 15636367197, 15634312573, 15631641950, 15628353235, 15624444193, 15619912386,
  15614755540, 15608971046, 15602556514, 15595509136, 15587826243, 15579505015, 15570542526, 15560935775, 15550681637, 15539776857,
  15528218089, 15516001868, 15503124607, 15489582601, 15475371979, 15460488869, 15444929100, 15428688338, 15411762080, 15394145640,
  15375834138, 15356822491, 15337105390, 15316677293, 15295532402, 15273664713, 15251067836, 15227735060, 15203659321, 15178833167,
  15153248720, 15126897631, 15099771026, 15071859465, 15043152799, 15013640115, 14983309616, 14952148466, 14920142601, 14887276447,
  14853532570, 14818891153, 14783328356, 14747381194, 14711047962, 14674326929, 14637216355, 14599776079, 14562033347, 14523893738,
  14485355449, 14446412391, 14407066989, 14367317384, 14327161696, 14286598024, 14245620061, 14204230258, 14162426654, 14120207268,
  14077570098, 14034508598, 13991016139, 13947099763, 13902766597, 13857996030, 13812781203, 13767138664, 13721061520, 13674552311,
  13627632727, 13580266992, 13532447961, 13484178127, 13435464917, 13386296127, 13336669326, 13286582045, 13236031807, 13185016092,
  13133537455, 13081593347, 13029176014, 12976282800, 12922916292, 12869073803, 12814763252, 12759971258, 12704678833, 12648893917,
  12592613625, 12535928651, 12478664691, 12420902028, 12362637648, 12303868494, 12244591469, 12184803431, 12124501195, 12063681531,
  12002335262, 11940464971, 11878067287, 11815138789, 11751676007, 11687675417, 11623127254, 11558034086, 11492392228, 11426197951,
  11359447443, 11292130377, 11224249309, 11155800270, 11086779201, 11017181989, 10947004454, 10876242348, 10804891351, 10732940144,
  10660391195, 10587239961, 10513481818, 10439112061, 10364125903, 10288606246, 10212621461, 10135990205, 10058722084, 9980796814,
  9902208888, 9822968087, 9743053317, 9662458778, 9581273580, 9499396523, 9416821421, 9333541989, 9249551783, 9164844240,
  9079412675, 8993267377, 8906384176, 8818755942, 8730375350, 8641252946, 8551363040, 8460697833, 8369268024, 8277046665,
  8184082938, 8090329974, 7995759506, 7900362518, 7804129720, 7707051603, 7609139265, 7510361782, 7410708859, 7310169941,
  7208734134, 7106412734, 7003171711, 6898999193, 6793882975, 6687844781, 6580855442, 6472849557, 6363867654, 6253883239,
  6142859177, 6030821303, 5917709434, 5803558969, 5688295486, 5571940159, 5454464167, 5335846657, 5216071687, 5095114949,
  4972950929, 4849560693, 4724920565, 4599006002, 4471793233, 4343249899, 4213371910, 4082103878, 3949413913, 3815268391,
  3679631506, 3542464986, 3403728966, 3263379798, 3121371954, 2977655982, 2832190310, 2684902934, 2535731898, 2384609994,
  2231463496, 2076211478, 1918765239, 1759025893, 1596887488, 1432218452, 1264877224, 1094700933, 921498971, 745047384,
  565072363, 381238549, 193118313, 0]

private def c172_out : List Nat :=
[0, 135571896, 270552900, 404943138, 538742734, 671951813, 804570501, 936598922, 1068037200, 1198885460,
  1329143825, 1458812417, 1587891358, 1716380769, 1844280770, 1971591479, 2098313014, 2224445489, 2349989019, 2474943716,
  2599309689, 2723087047, 2846275896, 2968876342, 3090888494, 3212312459, 3333148340, 3453396237, 3573056246, 3692128460,
  3810612968, 3928509854, 4045819202, 4162541091, 4278675595, 4394222784, 4509182723, 4623555471, 4737341082, 4850539606,
  4963151086, 5075175560, 5186613059, 5297463610, 5407727233, 5517403940, 5626493739, 5734996629, 5842912605, 5950241656,
  6056983761, 6163138893, 6268707016, 6373688086, 6478082052, 6581888852, 6685108417, 6787740668, 6889785517, 6991242866,
  7092112607, 7192394622, 7292088783, 7391194951, 7489712976, 7587642697, 7684983941, 7781736522, 7877900243, 7973474893,
  8068460248, 8162856070, 8256662108, 8349878097, 8442503755, 8534538787, 8625982880, 8716835707, 8807096922, 8896766163,
  8985843049, 9074327180, 9162218138, 9249515485, 9336218762, 9422327489, 9507841163, 9592759259, 9677081226, 9760806489,
  9843934447, 9926464471, 10008395904, 10089728059, 10170460217, 10250591628, 10330121506, 10409049028, 10487373334, 10565093522,
  10642208647, 10718717718, 10794619695, 10869913485, 10944597938, 11018671842, 11092133917, 11164982809, 11237217082, 11308835206,
  11379835545, 11450216334, 11519978940, 11589124712, 11657654983, 11725571066, 11792874615, 11859567432, 11925650762, 11991125829,
  12055993817, 12120255916, 12183913299, 12246967121, 12309418518, 12371268585, 12432518423, 12493169116, 12553221730, 12612677313,
  12671536870, 12729801360, 12787471778, 12844549155, 12901034396, 12956928360, 13012231999, 13066946218, 13121071931, 13174610175,
  13227561770, 13279927493, 13331708128, 13382904500, 13433517356, 13483547426, 13532995422, 13581862036, 13630147941, 13677853823,
  13724980348, 13771528132, 13817497774, 13862889883, 13907705050, 13951943907, 13995607006, 14038694786, 14081207727, 14123146292,
  14164511467, 14205303220, 14245521985, 14285168177, 14324242190, 14362744397, 14400675152, 14438034788, 14474823617, 14511041896,
  14546689896, 14581767866, 14616276034, 14650214606, 14683583767, 14716383644, 14748614379, 14780276090, 14811368874, 14841892805,
  14871847895, 14901234174, 14930051646, 14958300292, 14985980069, 15013090912, 15039632729, 15065605404, 15091008758, 15115842624,
  15140106813, 15163801107, 15186925264, 15209479016, 15231462576, 15252876556, 15273720508, 15293994044, 15313696660, 15332827822,
  15351387057, 15369373772, 15386787343, 15403627668, 15419894058, 15435585791, 15450702113, 15465242238, 15479205344, 15492590577,
  15505397147, 15517624129, 15529270560, 15540335441, 15550817841, 15560716684, 15570030855, 15578759309, 15586900848, 15594454569,
  15601419300, 15607793713, 15613576435, 15618766047, 15623361082, 15627360147, 15630761677, 15633564056, 15635765616, 15637364636,
  15638359471, 15638748286, 15638529190, 15637700230, 15636259591, 15634205300, 15631535014, 15628246640, 15624337943, 15619806485,
  15614649993, 15608865857, 15602451687, 15595404675, 15587722152, 15579401298, 15570439188, 15560832820, 15550579069, 15539674680,
  15528116306, 15515900483, 15503023624, 15489482024, 15475271812, 15460389116, 15444829764, 15428589423, 15411663590, 15394047579,
  15375736510, 15356725299, 15337008638, 15316580985, 15295436542, 15273569304, 15250972882, 15227640564, 15203565287, 15178739599,
  15153155621, 15126805005, 15099678876, 15071767795, 15043061612, 15013549415, 14983219406, 14952058749, 14920053380, 14887187726,
  14853444353, 14818803443, 14783241156, 14747294504, 14710961782, 14674241259, 14637131195, 14599691429, 14561949207, 14523810108,
  14485272329, 14446329781, 14406984889, 14367235794, 14327080616, 14286517454, 14245540001, 14204150708, 14162347614, 14120128738,
  14077492078, 14034431088, 13990939139, 13947023273, 13902690617, 13857920560, 13812706243, 13767064213, 13720987579, 13674478880,
  13627559806, 13580194580, 13532376059, 13484106735, 13435394035, 13386225754, 13336599463, 13286512692, 13235962964, 13184947759,
  13133469632, 13081526034, 13029109211, 12976216507, 12922850509, 12869008530, 12814698489, 12759907005, 12704615090, 12648830684,
  12592550902, 12535866438, 12478602988, 12420840835, 12362576965, 12303808321, 12244531805, 12184744277, 12124442551, 12063623397,
  12002277638, 11940407857, 11878010683, 11815082695, 11751620423, 11687620343, 11623072690, 11557980032, 11492338684, 11426144917,
  11359394918, 11292078362, 11224197804, 11155749275, 11086728716, 11017132014, 10946954989, 10876193393, 10804842906, 10732892209,
  10660343770, 10587193046, 10513435413, 10439066166, 10364080518, 10288561371, 10212577096, 10135946350, 10058678739, 9980753979,
  9902166563, 9822926272, 9743012012, 9662417983, 9581233295, 9499356748, 9416782156, 9333503234, 9249513538, 9164806505,
  9079375450, 8993230662, 8906347971, 8818720247, 8730340165, 8641218270, 8551328874, 8460664177, 8369234878, 8277014029,
  8184050812, 8090298358, 7995728400, 7900331922, 7804099634, 7707022027, 7609110199, 7510333226, 7410680813, 7310142405,
  7208707108, 7106386218, 7003145705, 6898973697, 6793857989, 6687820304, 6580831475, 6472826100, 6363844707, 6253860802,
  6142837249, 6030799885, 5917688526, 5803538571, 5688275598, 5571920781, 5454445299, 5335828299, 5216053839, 5095097611,
  4972934101, 4849544375, 4724904757, 4598990704, 4471778445, 4343235621, 4213358142, 4082090620, 3949401165, 3815256153,
  3679619778, 3542453768, 3403718258, 3263369600, 3121362265, 2977646803, 2832181641, 2684894775, 2535724249, 2384602855,
  2231456867, 2076205359, 1918759630, 1759020794, 1596882899, 1432214373, 1264873655, 1094697874, 921496422, 745045345,
  565070834, 381237530, 193117803, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 453 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 323 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 85050216 85709520 1000000 tailC_130_1024 323 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 196566012352 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    196566012352 * 659304 ^ 60 ≤ 3 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 453, (runPrimalTours 453 130 1024 60 (gsInitList180 453)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 453) (b := 130) (epsP := 1024) (s_sub_b := 323) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 85050216) (bp := 85709520) (p := 659304) (q := 1000000)
    (D := 1000000000) (A := 196566012352) (B := 3) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 453 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 281) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 453 172 44000 12 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 281) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 453 172 44000 26 u130 = c172_out := by
  have ha0 : runPrimalTours 453 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 453 172 44000 26 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 453 172 44000 t u130) (show (26 : Nat) = 14 + 12 from rfl)).trans
      ((runPrimalTours_add 453 172 44000 14 12 u130).trans
        ((congrArg (runPrimalTours 453 172 44000 12) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 453 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 453 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 135571895 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 453 W14_D_FIN W14_EPS_172 (runCone 453 w14OuterCone c172_out) = 135571895 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 135571895 D24 (568467 * 568467) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 453 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 453 453 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 453 453 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 453, (gsSchedUQ24_180 453 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 453 w14OuterStages = (runPrimalTours 453 172 W14_EPS_172 26 (runPrimalTours 453 130 W14_EPS_PRE 60 (gsInitList180 453))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 453 w14OuterStages = (runPrimalTours 453 172 44000 26 (runPrimalTours 453 130 1024 60 (gsInitList180 453))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 26 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 453 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 453) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 453) (le_refl 453)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 453) (le_refl 453)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 135571895 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 453 W14_D_FIN W14_EPS_172
            (runCone 453 w14OuterCone (gsSchedUQ24_180 453 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 453 W14_D_FIN W14_EPS_172 (runCone 453 w14OuterCone c172_out) := hmono_n
      _ = 135571895 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((135571895 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((568467 * 568467 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
