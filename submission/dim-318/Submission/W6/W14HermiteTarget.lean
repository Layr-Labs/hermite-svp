import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 318` Hermite Multiplier (`gamma = 17504864 / 1000000 = 17.504864`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `96048696` (`gamma_exact = 17.504784 <= 17.504864`).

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
def W14_GAMMA_NUM : Nat := 17504864
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 800706496, 1596361216, 2386964160, 3172515328, 3953014720, 4728462336, 5498858176, 6264202240, 7024494528,
  7779735040, 8529923776, 9275060736, 10015145920, 10750179328, 11480160960, 12205090816, 12924968896, 13639795200, 14349569728,
  15054292480, 15753963456, 16448582656, 17138150080, 17822665728, 18502129600, 19176541696, 19845902016, 20510210560, 21169467328,
  21823672320, 22472825536, 23116926976, 23755976640, 24389974528, 25018920640, 25642814976, 26261657536, 26875448320, 27484187328,
  28087874560, 28686510016, 29280093696, 29868625600, 30452105728, 31030534080, 31603910656, 32172235456, 32735508480, 33293729728,
  33846899200, 34395016896, 34938082816, 35476096960, 36009059328, 36536969920, 37059828736, 37577635776, 38090391040, 38598094528,
  39100746240, 39598346176, 40090894336, 40578390720, 41060835328, 41538228160, 42010569216, 42477858496, 42940096000, 43397281728,
  43849415680, 44296497856, 44738528256, 45175506880, 45607433728, 46034308800, 46456132096, 46872903616, 47284623360, 47691291328,
  48092907520, 48489471936, 48880984576, 49267445440, 49648854528, 50025211840, 50396517376, 50762771136, 51123973120, 51480123328,
  51831221760, 52177268416, 52518263296, 52854206400, 53185097728, 53510937280, 53831725056, 54147461056, 54458145280, 54763777728,
  55064358400, 55359887296, 55650364416, 55935789760, 56216163328, 56491485120, 56761755136, 57026973376, 57287139840, 57542254528,
  57792317440, 58037328576, 58277287936, 58512195520, 58742051328, 58966855360, 59186607616, 59401308096, 59610956800, 59815553728,
  60015098880, 60209592256, 60399033856, 60583423680, 60762761728, 60937048000, 61106282496, 61270465216, 61429596160, 61583675328,
  61732702720, 61876678336, 62015602176, 62149474240, 62278294528, 62402063040, 62520779776, 62634444736, 62743057920, 62846619328,
  62945128960, 63038586816, 63126992896, 63210347200, 63288649728, 63361900480, 63430099456, 63493246656, 63551342080, 63604385728,
  63652377600, 63695317696, 63733206016, 63766042560, 63793827328, 63816560320, 63834241536, 63846870976, 63854448640, 63856974528,
  63854448640, 63846870976, 63834241536, 63816560320, 63793827328, 63766042560, 63733206016, 63695317696, 63652377600, 63604385728,
  63551342080, 63493246656, 63430099456, 63361900480, 63288649728, 63210347200, 63126992896, 63038586816, 62945128960, 62846619328,
  62743057920, 62634444736, 62520779776, 62402063040, 62278294528, 62149474240, 62015602176, 61876678336, 61732702720, 61583675328,
  61429596160, 61270465216, 61106282496, 60937048000, 60762761728, 60583423680, 60399033856, 60209592256, 60015098880, 59815553728,
  59610956800, 59401308096, 59186607616, 58966855360, 58742051328, 58512195520, 58277287936, 58037328576, 57792317440, 57542254528,
  57287139840, 57026973376, 56761755136, 56491485120, 56216163328, 55935789760, 55650364416, 55359887296, 55064358400, 54763777728,
  54458145280, 54147461056, 53831725056, 53510937280, 53185097728, 52854206400, 52518263296, 52177268416, 51831221760, 51480123328,
  51123973120, 50762771136, 50396517376, 50025211840, 49648854528, 49267445440, 48880984576, 48489471936, 48092907520, 47691291328,
  47284623360, 46872903616, 46456132096, 46034308800, 45607433728, 45175506880, 44738528256, 44296497856, 43849415680, 43397281728,
  42940096000, 42477858496, 42010569216, 41538228160, 41060835328, 40578390720, 40090894336, 39598346176, 39100746240, 38598094528,
  38090391040, 37577635776, 37059828736, 36536969920, 36009059328, 35476096960, 34938082816, 34395016896, 33846899200, 33293729728,
  32735508480, 32172235456, 31603910656, 31030534080, 30452105728, 29868625600, 29280093696, 28686510016, 28087874560, 27484187328,
  26875448320, 26261657536, 25642814976, 25018920640, 24389974528, 23755976640, 23116926976, 22472825536, 21823672320, 21169467328,
  20510210560, 19845902016, 19176541696, 18502129600, 17822665728, 17138150080, 16448582656, 15753963456, 15054292480, 14349569728,
  13639795200, 12924968896, 12205090816, 11480160960, 10750179328, 10015145920, 9275060736, 8529923776, 7779735040, 7024494528,
  6264202240, 5498858176, 4728462336, 3953014720, 3172515328, 2386964160, 1596361216, 800706496, 0]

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
[0, 115850261, 230986260, 345408091, 459115840, 572109581, 684389376, 795955277, 906807325, 1016945547,
  1126369957, 1235080556, 1343077332, 1450360259, 1556929294, 1662784380, 1767925443, 1872352391, 1976065115, 2079063488,
  2181347364, 2282916577, 2383770942, 2483910251, 2583334275, 2682042762, 2780035437, 2877312000, 2973872125, 3069715460,
  3164841626, 3259250214, 3352940787, 3445912876, 3538165982, 3629699570, 3720513071, 3810605879, 3899977349, 3988626797,
  4076553495, 4163756673, 4250235513, 4335989150, 4421016668, 4505317095, 4588889402, 4671732501, 4753845238, 4835226390,
  4915874661, 4995788677, 5074966979, 5153408015, 5231110135, 5308071577, 5384290459, 5459764765, 5534492326, 5608470797,
  5681697623, 5754174927, 5825904877, 5896889522, 5967130747, 6036630485, 6105390632, 6173413767, 6240701109, 6307254483,
  6373075680, 6438166451, 6502528511, 6566163537, 6629073169, 6691259010, 6752722580, 6813465407, 6873488980, 6932794753,
  6991384140, 7049258518, 7106419177, 7162867419, 7218604506, 7273631663, 7327950075, 7381560839, 7434465063, 7486663816,
  7538158128, 7588948989, 7639037350, 7688424122, 7737110174, 7785096284, 7832383241, 7878971793, 7924862649, 7970056473,
  8014553890, 8058356157, 8101465047, 8143880924, 8185604224, 8226635224, 8266974156, 8306621325, 8345576872, 8383840892,
  8421414165, 8458296687, 8494488406, 8529989222, 8564798987, 8598917503, 8632344522, 8665079878, 8697123220, 8728474145,
  8759132196, 8789097001, 8818367994, 8846944554, 8874826145, 8902012030, 8928501855, 8954294908, 8979390266, 9003786944,
  9027483892, 9050479996, 9072774235, 9094365360, 9115252050, 9135432915, 9154906492, 9173671415, 9191726068, 9209068755,
  9225697700, 9241611309, 9256807774, 9271284800, 9285040419, 9298072477, 9310378550, 9321956432, 9332803470, 9342917305,
  9352295024, 9360933899, 9368831001, 9375983264, 9382387524, 9388040453, 9392938554, 9397078211, 9400455654, 9403066953,
  9404908026, 9405974575, 9406262302, 9405766519, 9404482326, 9402404606, 9399528004, 9395846913, 9391355464, 9386047497,
  9379916550, 9372955832, 9365158285, 9356516353, 9347022061, 9336666982, 9325442187, 9313338195, 9300344918, 9286451588,
  9271646707, 9255917857, 9239251631, 9221633479, 9203047505, 9183476222, 9162900189, 9141297562, 9118643430, 9094908096,
  9070697114, 9046018406, 9020858593, 8995198691, 8969046641, 8942399562, 8915348150, 8887718104, 8859589711, 8830959958,
  8801825793, 8772184120, 8742031802, 8711365656, 8680182457, 8648473029, 8616239960, 8583479882, 8550189377, 8516364978,
  8482003166, 8447094178, 8411640587, 8375638712, 8339084827, 8301975124, 8264299280, 8226059856, 8187252886, 8147874316,
  8107920037, 8067385874, 8026267583, 7984560848, 7942254356, 7899350579, 7855844979, 7811732937, 7767009753, 7721670646,
  7675798522, 7629461759, 7582479019, 7534859914, 7486584165, 7437646272, 7388056021, 7337792325, 7286849391, 7235316335,
  7183091965, 7130170100, 7076544464, 7022208619, 6967156010, 6911379960, 6854890766, 6797664265, 6739693336, 6680970663,
  6621506801, 6561276069, 6500270678, 6438501336, 6375941105, 6312639178, 6248548696, 6183641403, 6117908294, 6051340091,
  5983927298, 5915681025, 5846570361, 5776585024, 5705714474, 5633947830, 5561296404, 5487726182, 5413225307, 5337781591,
  5261416776, 5184101712, 5105771016, 5026465236, 4946157900, 4864811893, 4782453074, 4699021283, 4614551944, 4528970662,
  4442298638, 4354507080, 4265575165, 4175486983, 4084218261, 3991743522, 3898043869, 3803095667, 3706874416, 3609356392,
  3510509284, 3410329056, 3308760377, 3205771418, 3101328621, 2995396252, 2887936116, 2778908433, 2668269648, 2555974336,
  2441973158, 2326224668, 2208657002, 2089208362, 1967811719, 1844393551, 1718873169, 1591162148, 1461161926, 1328766943,
  1193846104, 1056258444, 915841861, 772406769, 625730647, 475541835, 321508555, 163210340, 0]

private def eVec130 : List Nat :=
[0, 18134852, 36106017, 53912952, 71555132, 89032049, 106343215, 123488157, 140466420, 157277565,
  173921171, 190396833, 206704162, 222842783, 238812340, 254612491, 270242909, 285703281, 300993311, 316112718,
  331061232, 345838600, 360444583, 374878955, 389141504, 403232031, 417150349, 430896288, 444469687, 457870399,
  471098289, 484153236, 497035129, 509743869, 522279372, 534641560, 546830372, 558845755, 570687667, 582356078,
  593850969, 605172331, 616320165, 627294482, 638095305, 648722666, 659176604, 669457173, 679564432, 689498450,
  699259308, 708847093, 718261903, 727503842, 736573025, 745469576, 754193625, 762745311, 771124783, 779332194,
  787367710, 795232651, 802928329, 810456048, 817817098, 825012763, 832044313, 838913012, 845620112, 852166857,
  858554479, 864784203, 870857244, 876774806, 882538086, 888148270, 893606537, 898914054, 904071981, 909081470,
  913943661, 918659689, 923230676, 927657740, 931941986, 936084514, 940086414, 943948768, 947672648, 951259121,
  954709242, 958024062, 961204620, 964251950, 967167077, 969951016, 972604779, 975129364, 977525768, 979794975,
  981937964, 983955706, 985849164, 987619294, 989267045, 990793359, 992199169, 993485403, 994652980, 995702813,
  996635808, 997452863, 998154870, 998742715, 999217275, 999579423, 999830022, 999969930, 1000000000, 999921076,
  999733996, 999439593, 999038692, 998532112, 997920666, 997205161, 996386397, 995465169, 994442264, 993318466,
  992094549, 990771285, 989349437, 987829763, 986213017, 984499944, 982691287, 980787779, 978790152, 976699128,
  974515426, 972239759, 969872835, 967415356, 964868017, 962231511, 959506523, 956693733, 953793818, 950807448,
  947735286, 944577995, 941336227, 938010633, 934601859, 931110543, 927537321, 923882822, 920147672, 916332492,
  912437897, 908464497, 904412899, 900283705, 896077511, 891794910, 887436490, 883002833, 878494518, 873912121,
  869256210, 864527351, 859726105, 854853029, 849908676, 844893593, 839808326, 834653413, 829429391, 824136792,
  818776141, 813347964, 807852780, 802291103, 796663447, 790970317, 785212217, 779389649, 773503106, 767553083,
  761603060, 755653037, 749703014, 743752991, 737802968, 731852945, 725902922, 719952899, 714002876, 708052853,
  702102830, 696152807, 690202784, 684252760, 678302736, 672352712, 666402688, 660452664, 654502640, 648552616,
  642602592, 636652568, 630702544, 624752520, 618802496, 612852472, 606902448, 600952424, 595002400, 589052376,
  583102352, 577152328, 571202304, 565252280, 559302256, 553352232, 547402208, 541452184, 535502160, 529552136,
  523602112, 517652088, 511702064, 505752040, 499802016, 493851992, 487901968, 481951944, 476001920, 470051896,
  464101872, 458151848, 452201824, 446251800, 440301776, 434351752, 428401728, 422451704, 416501680, 410551656,
  404601632, 398651608, 392701584, 386751560, 380801536, 374851512, 368901488, 362951464, 357001440, 351051416,
  345101392, 339151368, 333201344, 327251320, 321301296, 315351272, 309401248, 303451224, 297501200, 291551176,
  285601152, 279651128, 273701104, 267751080, 261801056, 255851032, 249901008, 243950984, 238000960, 232050936,
  226100912, 220150888, 214200864, 208250840, 202300816, 196350792, 190400768, 184450744, 178500720, 172550696,
  166600672, 160650648, 154700624, 148750600, 142800576, 136850552, 130900528, 124950504, 119000480, 113050456,
  107100432, 101150408, 95200384, 89250360, 83300336, 77350312, 71400288, 65450264, 59500240, 53550216,
  47600192, 41650168, 35700144, 29750120, 23800096, 17850072, 11900048, 5950024, 0]

private def u130 : List Nat :=
[0, 115850262, 230986261, 345408092, 459115841, 572109582, 684389377, 795955278, 906807326, 1016945548,
  1126369958, 1235080557, 1343077333, 1450360260, 1556929295, 1662784381, 1767925444, 1872352392, 1976065116, 2079063489,
  2181347365, 2282916578, 2383770943, 2483910252, 2583334276, 2682042763, 2780035438, 2877312001, 2973872126, 3069715461,
  3164841627, 3259250215, 3352940788, 3445912877, 3538165983, 3629699571, 3720513072, 3810605880, 3899977350, 3988626798,
  4076553496, 4163756674, 4250235514, 4335989151, 4421016669, 4505317096, 4588889403, 4671732502, 4753845239, 4835226391,
  4915874662, 4995788678, 5074966980, 5153408016, 5231110136, 5308071578, 5384290460, 5459764766, 5534492327, 5608470798,
  5681697624, 5754174928, 5825904878, 5896889523, 5967130748, 6036630486, 6105390633, 6173413768, 6240701110, 6307254484,
  6373075681, 6438166452, 6502528512, 6566163538, 6629073170, 6691259011, 6752722581, 6813465408, 6873488981, 6932794754,
  6991384141, 7049258519, 7106419178, 7162867420, 7218604507, 7273631664, 7327950076, 7381560840, 7434465064, 7486663817,
  7538158129, 7588948990, 7639037351, 7688424123, 7737110175, 7785096285, 7832383242, 7878971794, 7924862650, 7970056474,
  8014553891, 8058356158, 8101465048, 8143880925, 8185604225, 8226635225, 8266974157, 8306621326, 8345576873, 8383840893,
  8421414166, 8458296688, 8494488407, 8529989223, 8564798988, 8598917504, 8632344523, 8665079879, 8697123221, 8728474146,
  8759132197, 8789097002, 8818367995, 8846944555, 8874826146, 8902012031, 8928501856, 8954294909, 8979390267, 9003786945,
  9027483893, 9050479997, 9072774236, 9094365361, 9115252051, 9135432916, 9154906493, 9173671416, 9191726069, 9209068756,
  9225697701, 9241611310, 9256807775, 9271284801, 9285040420, 9298072478, 9310378551, 9321956433, 9332803471, 9342917306,
  9352295025, 9360933900, 9368831002, 9375983265, 9382387525, 9388040454, 9392938555, 9397078212, 9400455655, 9403066954,
  9404908027, 9405974576, 9406262303, 9405766520, 9404482327, 9402404607, 9399528005, 9395846914, 9391355465, 9386047498,
  9379916551, 9372955833, 9365158286, 9356516354, 9347022062, 9336666983, 9325442188, 9313338196, 9300344919, 9286451589,
  9271646708, 9255917858, 9239251632, 9221633480, 9203047506, 9183476223, 9162900190, 9141297563, 9118643431, 9094908097,
  9070697115, 9046018407, 9020858594, 8995198692, 8969046642, 8942399563, 8915348151, 8887718105, 8859589712, 8830959959,
  8801825794, 8772184121, 8742031803, 8711365657, 8680182458, 8648473030, 8616239961, 8583479883, 8550189378, 8516364979,
  8482003167, 8447094179, 8411640588, 8375638713, 8339084828, 8301975125, 8264299281, 8226059857, 8187252887, 8147874317,
  8107920038, 8067385875, 8026267584, 7984560849, 7942254357, 7899350580, 7855844980, 7811732938, 7767009754, 7721670647,
  7675798523, 7629461760, 7582479020, 7534859915, 7486584166, 7437646273, 7388056022, 7337792326, 7286849392, 7235316336,
  7183091966, 7130170101, 7076544465, 7022208620, 6967156011, 6911379961, 6854890767, 6797664266, 6739693337, 6680970664,
  6621506802, 6561276070, 6500270679, 6438501337, 6375941106, 6312639179, 6248548697, 6183641404, 6117908295, 6051340092,
  5983927299, 5915681026, 5846570362, 5776585025, 5705714475, 5633947831, 5561296405, 5487726183, 5413225308, 5337781592,
  5261416777, 5184101713, 5105771017, 5026465237, 4946157901, 4864811894, 4782453075, 4699021284, 4614551945, 4528970663,
  4442298639, 4354507081, 4265575166, 4175486984, 4084218262, 3991743523, 3898043870, 3803095668, 3706874417, 3609356393,
  3510509285, 3410329057, 3308760378, 3205771419, 3101328622, 2995396253, 2887936117, 2778908434, 2668269649, 2555974337,
  2441973159, 2326224669, 2208657003, 2089208363, 1967811720, 1844393552, 1718873170, 1591162149, 1461161927, 1328766944,
  1193846105, 1056258445, 915841862, 772406770, 625730648, 475541836, 321508556, 163210341, 0]

private def c172_out : List Nat :=
[0, 96048697, 191507974, 286378745, 380662046, 474358699, 567469480, 659995173, 751936603, 843294517,
  934069645, 1024262699, 1113874371, 1202905334, 1291356274, 1379227857, 1466520699, 1553235399, 1639372566, 1724932791,
  1809916706, 1894324863, 1978157701, 2061415700, 2144099323, 2226209556, 2307746367, 2388710190, 2469101440, 2548920510,
  2628167775, 2706843588, 2784948282, 2862482169, 2939445506, 3015838564, 3091661592, 3166914818, 3241598448, 3315712667,
  3389257602, 3462233395, 3534640164, 3606478006, 3677746994, 3748447142, 3818578478, 3888141007, 3957134711, 4025559546,
  4093415446, 4160702321, 4227420054, 4293568465, 4359147389, 4424156635, 4488595987, 4552465202, 4615764011, 4678492629,
  4740651667, 4802240677, 4863259271, 4923706945, 4983583165, 5042887458, 5101619231, 5159777860, 5217363243, 5274374691,
  5330811482, 5386672862, 5441958044, 5496666208, 5550796499, 5604348127, 5657320166, 5709711655, 5761521594, 5812749052,
  5863392953, 5913452182, 5962925693, 6011812290, 6060111069, 6107820858, 6154940329, 6201468109, 6247402778, 6292742871,
  6337486993, 6381633580, 6425181017, 6468127635, 6510471713, 6552211606, 6593345479, 6633871440, 6673787537, 6713091956,
  6751782722, 6789857494, 6827314178, 6864150539, 6900364139, 6935952705, 6970913626, 7005244514, 7038942560, 7072005095,
  7104429299, 7136212246, 7167350935, 7197842242, 7227682910, 7256869594, 7285398829, 7313267028, 7340470486, 7367005332,
  7392867694, 7418053400, 7442558117, 7466377342, 7489506389, 7511940378, 7533674225, 7554702622, 7575020026, 7594620641,
  7613498461, 7631647097, 7649059837, 7665729617, 7681648986, 7696810066, 7711204507, 7724823436, 7737657412, 7749696287,
  7760929147, 7771344196, 7780928597, 7789668286, 7797547689, 7804549373, 7810653521, 7815836291, 7820634697, 7825047033,
  7829071568, 7832706562, 7836011854, 7839014690, 7841620649, 7843827927, 7845630437, 7847030603, 7848026566, 7848616445,
  7848798341, 7848565946, 7847921711, 7846863675, 7845389857, 7843498255, 7841182323, 7838435432, 7835264624, 7831677026,
  7827652027, 7823182768, 7818285796, 7812954220, 7807190579, 7801016562, 7794396394, 7787322931, 7779798665, 7771831023,
  7763407800, 7754526566, 7745184853, 7735380183, 7725110036, 7714376967, 7703178426, 7691506660, 7679359013, 7666738073,
  7653641151, 7640076168, 7626029741, 7611482884, 7596443535, 7580908811, 7564969405, 7548451013, 7531433918, 7513915105,
  7495891519, 7477360061, 7458317590, 7438760921, 7418686825, 7398086123, 7376961400, 7355309284, 7333126354, 7310409139,
  7287154117, 7263351521, 7239003921, 7214107631, 7188658922, 7162653981, 7136082483, 7108946983, 7081243512, 7052968010,
  7024116365, 6994684398, 6964667860, 6934062431, 6902856792, 6871053411, 6838647745, 6805635170, 6772010981, 6737770391,
  6702996301, 6667757084, 6631871395, 6595348842, 6558169139, 6520326780, 6481831547, 6442662344, 6402813372, 6362373741,
  6321242252, 6279412717, 6236878853, 6193634215, 6149672240, 6104986243, 6059586513, 6013448880, 5966566213, 5918931188,
  5870554351, 5821410013, 5771490374, 5720806133, 5669330341, 5617112182, 5564104786, 5510279886, 5455628465, 5400141234,
  5343808685, 5286641915, 5228610000, 5169702645, 5109909295, 5049219056, 4987643223, 4925147768, 4861720818, 4797350167,
  4732057540, 4665813768, 4598553450, 4530317114, 4461078267, 4390799772, 4319507466, 4247141165, 4173736268, 4099218353,
  4023608594, 3946878170, 3869006228, 3789976825, 3709765654, 3628347202, 3545702533, 3461807972, 3376638977, 3290171776,
  3202374009, 3113241587, 3022719123, 2930774726, 2837374771, 2742483454, 2646062501, 2548072048, 2448468447, 2347206170,
  2244235766, 2139515662, 2032973854, 1924548386, 1814172050, 1701771120, 1587264670, 1470563999, 1351570220, 1230177382,
  1106253914, 979658253, 850227529, 717771134, 582065115, 442835662, 299747415, 152372746, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 318 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 188 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 54289005 54709850 1000000 tailC_130_1024 188 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 107141778924 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    107141778924 * 420845 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 318, (runPrimalTours 318 130 1024 40 (gsInitList180 318)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 318) (b := 130) (epsP := 1024) (s_sub_b := 188) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 54289005) (bp := 54709850) (p := 420845) (q := 1000000)
    (D := 1000000000) (A := 107141778924) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 318 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 146) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 318 W14_D_FIN W14_EPS_172 (runCone 318 w14OuterCone c172_out) = 96048696 := by
  change gsClosingVal 318 172 44000 c172_out = 96048696
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 96048696 D24 (17504864 * 17504864) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 318 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 318 318 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 318 318 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 318, (gsSchedUQ24_180 318 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 318 w14OuterStages = (runPrimalTours 318 172 W14_EPS_172 12 (runPrimalTours 318 130 W14_EPS_PRE 40 (gsInitList180 318))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 318 w14OuterStages = (runPrimalTours 318 172 44000 12 (runPrimalTours 318 130 1024 40 (gsInitList180 318))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 318 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 318) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 318) (le_refl 318)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 318) (le_refl 318)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 96048696 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 318 W14_D_FIN W14_EPS_172
            (runCone 318 w14OuterCone (gsSchedUQ24_180 318 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 318 W14_D_FIN W14_EPS_172 (runCone 318 w14OuterCone c172_out) := hmono_n
      _ = 96048696 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((96048696 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((17504864 * 17504864 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
